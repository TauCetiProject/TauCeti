/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Topology.MetricSpace.Ultra.Completion
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic
import TauCeti.Topology.Algebra.UniformRing

/-!
# Adjoining all rational powers of a unit to an ultrametric ring

Let `L` be an ultrametric seminormed commutative ring and `u` a unit of `L` such that
`‖u x‖ = c ‖x‖` for all `x`. This file constructs a complete ring `L⟨u ^ ℚ⟩` over `L` with a
compatible system of powers `u ^ j`, for `j ∈ ℚ`, such that `‖u ^ j x‖ = c ^ j ‖x‖`. It is the
completion of `L[ℚ] ⧸ (T - u)`, where `L[ℚ]` is the ring of polynomials in `T` with rational
exponents.

Modulo `T - u`, an element `∑ aᵢ Tⁱ` of `L[ℚ]` has the coefficients `x_j = ∑_{n ∈ ℤ} a_{j + n} uⁿ`.
They satisfy `x_{j + 1} = u⁻¹ x_j`, and the seminorm is `sup_j c ^ j ‖x_j‖`. It is submultiplicative
because the `j`-th coefficient of `x y` is `∑ x_k y_{j - k}`, where `k` runs over `[0, 1)`. The
element `T - u` has seminorm zero, so the completion of `L[ℚ]` for this seminorm is the ring sought.

If `L` is complete and Hausdorff, then the coefficient `x ↦ x₀` extends to a continuous `L`-linear
retraction of `L → L⟨u ^ ℚ⟩`. So properties of `L⟨u ^ ℚ⟩` which descend along retractions hold
for `L`. For instance `L` is sousperfectoid if `L⟨u ^ ℚ⟩` is perfectoid.

## Main definitions

* `TauCeti.RationalPowers`: the ring `L[ℚ]` with the above seminorm.
* `TauCeti.RationalPowersCompletion`: the ring `L⟨u ^ ℚ⟩`.
* `TauCeti.RationalPowersCompletion.powerHom`, `TauCeti.RationalPowersCompletion.power`: the
  powers `u ^ j`, as a homomorphism from `Multiplicative ℚ` and as a function of `j`.
* `TauCeti.RationalPowersCompletion.coeff`: the coefficient of `u ^ j`, as a map `L⟨u ^ ℚ⟩ → L`.

## Main results

* `TauCeti.RationalPowersCompletion.power_add`, `TauCeti.RationalPowersCompletion.power_intCast`:
  the powers `u ^ j` are multiplicative in `j` and extend the integral powers of `u`.
* `TauCeti.RationalPowersCompletion.norm_power_mul`,
  `TauCeti.RationalPowersCompletion.norm_algebraMap`: `‖u ^ j x‖ = c ^ j ‖x‖`, and
  `L → L⟨u ^ ℚ⟩` preserves the norm.
* `TauCeti.RationalPowersCompletion.exists_norm_sub_sum_lt`: the finite sums `∑ bₖ u ^ k` with
  `k ∈ [0, 1)` are dense.
* `TauCeti.RationalPowersCompletion.norm_eq_iSup_coeff`,
  `TauCeti.RationalPowersCompletion.ext_coeff`: the norm of `x` is the supremum over `j` of `c ^ j`
  times the norm of the coefficient of `u ^ j`, and `x` is determined by its coefficients.
* `TauCeti.RationalPowersCompletion.coeff_algebraMap_mul`,
  `TauCeti.RationalPowersCompletion.coeff_zero_algebraMap`: the coefficient of `u ^ 0` is an
  `L`-linear retraction of `L → L⟨u ^ ℚ⟩`.
* `TauCeti.RationalPowersCompletion.lift`, `TauCeti.RationalPowersCompletion.ringHom_ext`: the
  universal property. Continuous ring homomorphisms from `L⟨u ^ ℚ⟩` to a semiring with a Hausdorff
  topology are determined by the images of `L` and of the `u ^ j`. A ring homomorphism `φ` from `L`
  to a complete Hausdorff ultrametric commutative ring and a multiplicative system `w(j)` of
  rational powers of `φ(u)` extend to `L⟨u ^ ℚ⟩` if they satisfy a joint bound
  `‖φ(a) w(j)‖ ≤ C c ^ j ‖a‖`, for all `a ∈ L` and `j ∈ ℚ`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015), §5.3,
  for the use of such extensions for period rings.
-/

public section

open UniformSpace AddMonoidAlgebra

namespace TauCeti

namespace RationalPowers

section Component

variable {L : Type*} [CommSemiring L] (u : Lˣ)

/-- The coefficient of `T ^ t` after substituting `T = u`: it is `u ^ t` if `t` is an integer,
and `0` otherwise. -/
private noncomputable def intPow (t : ℚ) : L :=
  if Int.fract t = 0 then ((u ^ ⌊t⌋ : Lˣ) : L) else 0

private theorem intPow_add_intCast (t : ℚ) (n : ℤ) :
    intPow u (t + n) = intPow u t * ((u ^ n : Lˣ) : L) := by
  simp [intPow, zpow_add]

private theorem intPow_sub_fract (i t : ℚ) :
    intPow u (i - t) = ((u ^ ⌊i⌋ : Lˣ) : L) * intPow u (Int.fract i - t) := by
  rw [mul_comm, ← intPow_add_intCast, Int.fract]
  congr 1
  ring

/-- The coefficient of `T ^ j` in a polynomial with rational exponents modulo `T = u`: the
coefficient in `∑ aᵢ Tⁱ` is `∑_{n ∈ ℤ} a_{j + n} uⁿ`. -/
noncomputable def component (j : ℚ) : L[ℚ] →ₗ[L] L :=
  Finsupp.linearCombination L (fun i ↦ intPow u (i - j)) ∘ₗ (coeffLinearEquiv L).toLinearMap

private theorem component_single_eq (j i : ℚ) (a : L) :
    component u j (single i a) = a * intPow u (i - j) := by
  simp [component]

/-- The coefficient of `T ^ j` in `a T ^ i` is `a u ^ (i - j)` if `i - j` is an integer, and `0`
otherwise. -/
theorem component_single (j i : ℚ) (a : L) : component u j (single i a) =
    if Int.fract (i - j) = 0 then a * ((u ^ ⌊i - j⌋ : Lˣ) : L) else 0 := by
  rw [component_single_eq, intPow, mul_ite, mul_zero]

/-- The coefficient of `T ^ j` in the monomial `a T ^ j` is `a`. -/
@[simp]
theorem component_single_self (j : ℚ) (a : L) : component u j (single j a) = a := by
  simp [component_single]

private theorem component_eq_sum (j : ℚ) (x : L[ℚ]) :
    component u j x = ∑ i ∈ x.coeff.support, x.coeff i * intPow u (i - j) := by
  simp [component, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The coefficients modulo `T = u` of the product with a monomial `a T ^ i`. -/
@[simp]
theorem component_single_mul (j i : ℚ) (a : L) (y : L[ℚ]) :
    component u j (single i a * y) = a * component u (j - i) y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp [mul_add, hy, hz]
  | single k b =>
    rw [single_mul_single, component_single_eq, component_single_eq, mul_assoc]
    congr 3
    ring

/-- The components are periodic up to powers of `u`. -/
theorem component_sub_intCast (j : ℚ) (n : ℤ) (y : L[ℚ]) :
    component u (j - n) y = ((u ^ n : Lˣ) : L) * component u j y := by
  simp_rw [component_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show i - (j - n) = i - j + n by ring, intPow_add_intCast]
  ring

/-- An additive map on `L[ℚ]` which does not distinguish `T` from `u` is determined by its values on
the monomials `x_k T ^ k`, where `x_k` is the component of `x` for `k ∈ [0, 1)`. -/
private theorem map_eq_sum_component {E : Type*} [AddCommMonoid E] (ψ : L[ℚ] →+ E)
    (hψ : ∀ (i : ℚ) (n : ℤ) (a : L),
      ψ (single (i + n) a) = ψ (single i (a * ((u ^ n : Lˣ) : L)))) (x : L[ℚ]) :
    ψ x = ∑ k ∈ x.coeff.support.image Int.fract, ψ (single k (component u k x)) := by
  classical
  conv_lhs => rw [← sum_coeff_single x, Finsupp.sum, map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.fract) (t := x.coeff.support.image Int.fract)
    fun i hi ↦ Finset.mem_image_of_mem _ hi]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
  rw [component_eq_sum, ← singleAddHom_apply, ← AddMonoidHom.comp_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AddMonoidHom.comp_apply, singleAddHom_apply, intPow_sub_fract]
  split_ifs with h
  · have hi := hψ (Int.fract i) ⌊i⌋ (x.coeff i)
    rw [Int.fract_add_floor] at hi
    rw [hi, h]
    simp [intPow]
  · have h' : Int.fract (Int.fract i - Int.fract l) ≠ 0 := fun h0 ↦ h <| by
      obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp h0
      simpa using Int.fract_eq_fract.mpr ⟨n, hn.symm⟩
    rw [intPow, ite_eq_right h']
    simp

/-- **The components of a product**: only the representatives `k ∈ [0, 1)` of the exponents of `x`
contribute. -/
theorem component_mul (j : ℚ) (x y : L[ℚ]) :
    component u j (x * y) =
      ∑ k ∈ x.coeff.support.image Int.fract, component u k x * component u (j - k) y := by
  have h := map_eq_sum_component u ((component u j : L[ℚ] →+ L).comp (.mulRight y)) (fun i n a ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, AddMonoidHom.coe_ofClass,
      component_single_mul]
    rw [← sub_sub, component_sub_intCast, mul_assoc]) x
  simpa only [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, AddMonoidHom.coe_ofClass,
    component_single_mul] using h

end Component

section Seminorm

variable {L : Type*} [SeminormedCommRing L] {u : Lˣ} {c : ℝ} (hc : 0 < c)
  (hu : ∀ x : L, ‖(u : L) * x‖ = c * ‖x‖)

include hc hu in
private theorem norm_mul_intPow_le (a : L) (t : ℚ) : ‖a * intPow u t‖ ≤ c ^ (t : ℝ) * ‖a‖ := by
  rw [intPow]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.fract_eq_zero_iff.mp h
    have h := apply_zpow_smul (f := (‖·‖ : L → ℝ)) (a := u) (b := Units.mk0 c hc.ne')
      (fun x ↦ by simp [Units.smul_def, hu]) n a
    rw [Int.floor_intCast, mul_comm]
    simpa [Units.smul_def] using h.le
  · simpa using by positivity

include hc hu in
private theorem rpow_mul_norm_component_le (j : ℚ) (x : L[ℚ]) :
    c ^ (j : ℝ) * ‖component u j x‖ ≤ ∑ i ∈ x.coeff.support, c ^ (i : ℝ) * ‖x.coeff i‖ := by
  rw [component_eq_sum]
  grw [norm_sum_le, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  grw [norm_mul_intPow_le hc hu]
  rw [← mul_assoc, ← Real.rpow_add hc]
  simp

include hc hu in
private theorem bddAbove_component (x : L[ℚ]) :
    BddAbove (Set.range fun j : ℚ ↦ c ^ (j : ℝ) * ‖component u j x‖) :=
  ⟨_, Set.forall_mem_range.mpr fun j ↦ rpow_mul_norm_component_le hc hu j x⟩

variable [IsUltrametricDist L]

/-- The seminorm `x ↦ sup_j c ^ j ‖x_j‖`, where `x_j` is the coefficient of `T ^ j` modulo
`T = u`. -/
noncomputable def seminorm : RingSeminorm L[ℚ] where
  toFun x := ⨆ j : ℚ, c ^ (j : ℝ) * ‖component u j x‖
  map_zero' := by simp
  add_le' x y := ciSup_le fun j ↦ by
    grw [map_add, norm_add_le, mul_add]
    exact add_le_add (le_ciSup (bddAbove_component hc hu x) j)
      (le_ciSup (bddAbove_component hc hu y) j)
  neg' x := by simp
  mul_le' x y := ciSup_le fun j ↦ by
    have h0 (z : L[ℚ]) : 0 ≤ ⨆ j : ℚ, c ^ (j : ℝ) * ‖component u j z‖ :=
      Real.iSup_nonneg fun j ↦ by positivity
    rw [component_mul, ← le_div_iff₀' (by positivity)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (h0 x) (h0 y)) (by positivity)) fun k _ ↦ ?_
    rw [le_div_iff₀' (by positivity)]
    calc c ^ (j : ℝ) * ‖component u k x * component u (j - k) y‖
        ≤ c ^ (j : ℝ) * (‖component u k x‖ * ‖component u (j - k) y‖) := by
          grw [norm_mul_le]
      _ = (c ^ (k : ℝ) * ‖component u k x‖) *
            (c ^ ((j - k : ℚ) : ℝ) * ‖component u (j - k) y‖) := by
          have : c ^ (j : ℝ) = c ^ (k : ℝ) * c ^ ((j - k : ℚ) : ℝ) := by
            rw [← Real.rpow_add hc]; simp
          rw [this]; ring
      _ ≤ _ := mul_le_mul (le_ciSup (bddAbove_component hc hu x) k)
          (le_ciSup (bddAbove_component hc hu y) (j - k)) (by positivity) (h0 x)

/-- The defining formula of `TauCeti.RationalPowers.seminorm`. -/
theorem seminorm_apply (x : L[ℚ]) :
    seminorm hc hu x = ⨆ j : ℚ, c ^ (j : ℝ) * ‖component u j x‖ :=
  (rfl)

/-- The seminorm bounds the coefficients modulo `T = u`. -/
theorem rpow_mul_norm_component_le_seminorm (j : ℚ) (x : L[ℚ]) :
    c ^ (j : ℝ) * ‖component u j x‖ ≤ seminorm hc hu x :=
  le_ciSup (bddAbove_component hc hu x) j

private theorem seminorm_eq_zero {x : L[ℚ]} (h : ∀ j, component u j x = 0) :
    seminorm hc hu x = 0 := by
  simp [seminorm_apply, h]

private theorem isNonarchimedean_seminorm : IsNonarchimedean (seminorm hc hu) := fun x y ↦
  ciSup_le fun j ↦ by
    grw [map_add, IsUltrametricDist.norm_add_le_max, mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max (rpow_mul_norm_component_le_seminorm hc hu j x)
      (rpow_mul_norm_component_le_seminorm hc hu j y)

/-- Multiplication by `T ^ j` multiplies the seminorm by `c ^ j`. -/
private theorem seminorm_single_one_mul (j : ℚ) (x : L[ℚ]) :
    seminorm hc hu (single j 1 * x) = c ^ (j : ℝ) * seminorm hc hu x := by
  rw [seminorm_apply, seminorm_apply, Real.mul_iSup_of_nonneg (by positivity),
    ← (Equiv.addRight j).iSup_comp]
  refine iSup_congr fun i ↦ ?_
  rw [component_single_mul, one_mul, Equiv.coe_addRight, add_sub_cancel_right, ← mul_assoc,
    ← Real.rpow_add hc]
  simp [add_comm]

/-- The seminorm of a constant is its norm. -/
private theorem seminorm_single_zero (a : L) : seminorm hc hu (single 0 a) = ‖a‖ := by
  refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
  · rw [component_single_eq]
    grw [norm_mul_intPow_le hc hu]
    rw [← mul_assoc, ← Real.rpow_add hc]
    simp
  · simpa [component_single_eq, intPow] using
      rpow_mul_norm_component_le_seminorm hc hu 0 (single 0 a)

/-- The seminorm does not distinguish `T` from `u`. -/
private theorem seminorm_single_one_sub :
    seminorm hc hu (single 1 1 - single 0 (u : L)) = 0 :=
  seminorm_eq_zero hc hu fun j ↦ by
    have h := intPow_add_intCast u (0 - j) 1
    rw [map_sub, component_single_eq, component_single_eq, one_mul, mul_comm, sub_eq_zero]
    simpa [sub_eq_add_neg, add_comm] using h

/-- Every element is, up to seminorm zero, a combination of the `T ^ k` for `k ∈ [0, 1)`. -/
private theorem seminorm_sub_sum (x : L[ℚ]) :
    seminorm hc hu (x - ∑ k ∈ x.coeff.support.image Int.fract, single k (component u k x)) = 0 :=
  seminorm_eq_zero hc hu fun j ↦ by
    have h := component_mul u j x 1
    rw [mul_one] at h
    rw [map_sub, map_sum, h, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [component_single_eq, one_def, component_single_eq]
    simp

end Seminorm

end RationalPowers

section Ring

variable {L : Type*} [SeminormedCommRing L] [IsUltrametricDist L] {u : Lˣ} {c : ℝ} (hc : 0 < c)
  (hu : ∀ x : L, ‖(u : L) * x‖ = c * ‖x‖)

/-- **The polynomials with rational exponents over `L`, seminormed so that `T = u`**. Here `u` is a
unit of `L` with `‖u x‖ = c ‖x‖`, and the seminorm of `x` is the supremum over `j ∈ ℚ` of
`c ^ j ‖x_j‖`, where `x_j ∈ L` is the coefficient of `T ^ j` modulo `T = u`. Its completion
`TauCeti.RationalPowersCompletion` adjoins to `L` a compatible system of rational powers of `u`. -/
-- The body is exposed because the algebraic structures below are transferred from `L[ℚ]` along it.
@[expose]
def RationalPowers (_hc : 0 < c) (_hu : ∀ x : L, ‖(u : L) * x‖ = c * ‖x‖) : Type _ :=
  L[ℚ]

namespace RationalPowers

local notation "R" => RationalPowers hc hu

noncomputable instance : CommRing R := inferInstanceAs (CommRing L[ℚ])

noncomputable instance : Algebra L R := inferInstanceAs (Algebra L L[ℚ])

/-- The ring isomorphism between `TauCeti.RationalPowers` and the monoid algebra `L[ℚ]`. -/
noncomputable def equiv : R ≃ₐ[L] L[ℚ] := AlgEquiv.refl

noncomputable instance : SeminormedCommRing R where
  __ := RingSeminorm.toSeminormedRing (show RingSeminorm R from seminorm hc hu)
  mul_comm := mul_comm

/-- The norm is the seminorm `TauCeti.RationalPowers.seminorm`. -/
theorem norm_def (x : R) : ‖x‖ = seminorm hc hu (equiv hc hu x) := (rfl)

@[simp]
theorem norm_equiv_symm (x : L[ℚ]) : ‖(equiv hc hu).symm x‖ = seminorm hc hu x := (rfl)

instance : IsUltrametricDist R :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (isNonarchimedean_seminorm hc hu)

/-- The structure map of `L` preserves the norm. -/
@[simp]
theorem norm_algebraMap (a : L) : ‖algebraMap L R a‖ = ‖a‖ := by
  simpa [norm_def] using seminorm_single_zero hc hu a

instance : UniformContinuousConstSMul L R :=
  ⟨fun x ↦ by
    simp_rw [Algebra.smul_def]
    exact (Ring.uniformContinuousConstSMul _).uniformContinuous_const_smul _⟩

end RationalPowers

/-- **The ring `L⟨u ^ ℚ⟩` obtained from `L` by adjoining a compatible system of rational powers of
`u`**, completed for the norm with `‖u ^ j x‖ = c ^ j ‖x‖`. Here `u` is a unit of `L` with
`‖u x‖ = c ‖x‖`. -/
abbrev RationalPowersCompletion : Type _ := Completion (RationalPowers hc hu)

namespace RationalPowersCompletion

open RationalPowers

local notation "R" => RationalPowers hc hu

local notation "D" => RationalPowersCompletion hc hu

/-- The homomorphism `j ↦ u ^ j` from `ℚ` to the multiplicative monoid of `L⟨u ^ ℚ⟩`. It is the
system of powers needed to map into `L⟨u ^ ℚ⟩` by `TauCeti.RationalPowersCompletion.lift`. -/
noncomputable def powerHom : Multiplicative ℚ →* D :=
  (Completion.coeRingHom.comp ((equiv hc hu).symm : L[ℚ] →+* R) : L[ℚ] →* D).comp (of L ℚ)

/-- The power `u ^ j` for `j ∈ ℚ`. -/
noncomputable def power (j : ℚ) : D := powerHom hc hu (.ofAdd j)

/-- The homomorphism `TauCeti.RationalPowersCompletion.powerHom` sends `j` to `u ^ j`. -/
@[simp]
theorem powerHom_ofAdd (j : ℚ) : powerHom hc hu (.ofAdd j) = power hc hu j :=
  (rfl)

private theorem coe_equiv_symm_single_one (j : ℚ) :
    (((equiv hc hu).symm (single j 1) : R) : D) = power hc hu j := by
  simp [power, powerHom]

/-- The monomial `a T ^ j` becomes `a u ^ j` in the completion. -/
@[simp]
theorem coe_equiv_symm_single (j : ℚ) (a : L) :
    (((equiv hc hu).symm (single j a) : R) : D) = algebraMap L D a * power hc hu j := by
  have h : (single j a : L[ℚ]) = a • single j 1 := by simp
  rw [h, map_smul, Completion.coe_smul, coe_equiv_symm_single_one, Algebra.smul_def]

@[simp]
theorem power_zero : power hc hu 0 = 1 := by
  rw [← powerHom_ofAdd, ofAdd_zero, map_one]

/-- Powers with rational exponents add: `u ^ (i + j) = u ^ i * u ^ j`. -/
theorem power_add (i j : ℚ) : power hc hu (i + j) = power hc hu i * power hc hu j := by
  simp_rw [← powerHom_ofAdd, ofAdd_add, map_mul]

/-- `u ^ (n j)` is the `n`-th power of `u ^ j`. In particular `u ^ (1 / n)` is an `n`-th root of
`u` for `n > 0`. -/
theorem power_natCast_mul (n : ℕ) (j : ℚ) : power hc hu (n * j) = power hc hu j ^ n := by
  rw [← powerHom_ofAdd, ← powerHom_ofAdd, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

/-- The first power of `u` is `u`. -/
@[simp]
theorem power_one : power hc hu 1 = algebraMap L D u := by
  have h : ‖(equiv hc hu).symm (single 1 1 - single 0 (u : L))‖ = 0 := by
    rw [norm_equiv_symm, seminorm_single_one_sub]
  rw [← Completion.norm_coe, norm_eq_zero, map_sub, Completion.coe_sub, sub_eq_zero] at h
  simpa using h

/-- The rational powers of `u` are units. -/
theorem isUnit_power (j : ℚ) : IsUnit (power hc hu j) :=
  powerHom_ofAdd hc hu j ▸ (Group.isUnit _).map (powerHom hc hu)

/-- The integral powers of `u` are those of `L`. -/
@[simp]
theorem power_intCast (n : ℤ) : power hc hu n = algebraMap L D ((u ^ n : Lˣ) : L) := by
  simpa [← map_zpow, ← ofAdd_zsmul] using (Units.map_val_zpow (g := algebraMap L D) (u := u)
    (v := (powerHom hc hu).toHomUnits (.ofAdd 1)) (by simp) n).symm

/-- Multiplication by `u ^ j` multiplies the norm by `c ^ j`. -/
@[simp]
theorem norm_power_mul (j : ℚ) (x : D) : ‖power hc hu j * x‖ = c ^ (j : ℝ) * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [← coe_equiv_symm_single_one, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe]
    simpa [norm_def] using seminorm_single_one_mul hc hu j (equiv hc hu x)

/-- The structure map `L → L⟨u ^ ℚ⟩` preserves the norm. In particular it is injective if `L` is
Hausdorff. -/
@[simp]
theorem norm_algebraMap (a : L) : ‖algebraMap L D a‖ = ‖a‖ := by
  rw [Completion.algebraMap_def, Completion.norm_coe, RationalPowers.norm_algebraMap]

/-- The norm of `a u ^ j` is `c ^ j ‖a‖`. -/
@[simp]
theorem norm_algebraMap_mul_power (a : L) (j : ℚ) :
    ‖algebraMap L D a * power hc hu j‖ = c ^ (j : ℝ) * ‖a‖ := by
  rw [mul_comm, norm_power_mul, norm_algebraMap]

/-- The norm of `u ^ j` is `c ^ j ‖1‖`. -/
@[simp]
theorem norm_power (j : ℚ) : ‖power hc hu j‖ = c ^ (j : ℝ) * ‖(1 : L)‖ := by
  simpa using norm_algebraMap_mul_power hc hu 1 j

/-- **Finite combinations of the powers `u ^ k` for `k ∈ [0, 1)` are dense.** -/
theorem exists_norm_sub_sum_lt (x : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℚ) (b : ℚ → L), (∀ k ∈ F, Int.fract k = k) ∧
      ‖x - ∑ k ∈ F, algebraMap L D (b k) * power hc hu k‖ < ε := by
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  let z := equiv hc hu y
  refine ⟨z.coeff.support.image Int.fract, fun k ↦ component u k z, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    exact Int.fract_fract i
  have h : ‖(y : D) - ∑ k ∈ z.coeff.support.image Int.fract,
      algebraMap L D (component u k z) * power hc hu k‖ = 0 := by
    have h' := seminorm_sub_sum hc hu z
    rw [← norm_equiv_symm, ← Completion.norm_coe, map_sub, map_sum, Completion.coe_sub,
      ← Completion.coe_coeRingHom, map_sum] at h'
    simpa [z] using h'
  calc _ = ‖(x - y) + (y - ∑ k ∈ z.coeff.support.image Int.fract,
          algebraMap L D (component u k z) * power hc hu k)‖ := by rw [sub_add_sub_cancel]
    _ < ε := by grw [norm_add_le, h, add_zero, ← dist_eq_norm]; exact hy

section Lift

/-- **Continuous ring homomorphisms out of `L⟨u ^ ℚ⟩` are determined by their values** on `L` and on
the powers `u ^ j`, if the target is a semiring with a Hausdorff topology. -/
theorem ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {ψ ψ' : D →+* E} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (h : ∀ a, ψ (algebraMap L D a) = ψ' (algebraMap L D a))
    (hpower : ∀ j, ψ (power hc hu j) = ψ' (power hc hu j)) : ψ = ψ' := by
  refine Completion.ringHom_ext_of_continuous hψ hψ' ?_
  have hcomp : (ψ.comp (Completion.coeRingHom : R →+* D)).comp
        ((equiv hc hu).symm : L[ℚ] →+* R) =
      (ψ'.comp (Completion.coeRingHom : R →+* D)).comp ((equiv hc hu).symm : L[ℚ] →+* R) := by
    refine AddMonoidAlgebra.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_
    · simpa using h a
    · simpa using hpower j
  refine RingHom.ext fun x ↦ ?_
  simpa using RingHom.congr_fun hcomp (equiv hc hu x)

variable {E : Type*} [NormedCommRing E] [IsUltrametricDist E] (φ : L →+* E)
  (w : Multiplicative ℚ →* E) (hw : w (.ofAdd 1) = φ u) {C : ℝ}
  (hC : ∀ (a : L) (j : ℚ), ‖φ a * w (.ofAdd j)‖ ≤ C * (c ^ (j : ℝ) * ‖a‖))

include hw hC in
/-- The substitution `∑ aᵢ Tⁱ ↦ ∑ φ(aᵢ) w(i)` is bounded for the seminorm of `L[ℚ]`. It factors
through `T = u`, so that only the exponents in `[0, 1)` matter, and the target is ultrametric. -/
private theorem norm_liftNCRingHom_le (x : L[ℚ]) :
    ‖liftNCRingHom φ w (fun _ _ ↦ .all _ _) x‖ ≤ max C 0 * seminorm hc hu x := by
  have hwn (n : ℤ) : φ ((u ^ n : Lˣ) : L) = w (.ofAdd (n : ℚ)) := by
    simpa [← map_zpow, ← ofAdd_zsmul] using
      Units.map_val_zpow (v := w.toHomUnits (.ofAdd 1)) hw.symm n
  have h := map_eq_sum_component u (liftNCRingHom φ w fun _ _ ↦ .all _ _ : L[ℚ] →+ E)
    (fun i n a ↦ by
      simp [ofAdd_add, hwn, mul_assoc, mul_comm (w (.ofAdd i))]) x
  simp only [AddMonoidHom.coe_ofClass, liftNCRingHom_single] at h
  rw [h]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
  refine (hC _ k).trans ?_
  gcongr
  · exact le_max_left C 0
  · exact rpow_mul_norm_component_le_seminorm hc hu k x

variable [CompleteSpace E]

/-- **The universal property of `L⟨u ^ ℚ⟩`.** Let `φ : L → E` be a ring homomorphism to a complete
Hausdorff ultrametric commutative ring, and `w(j)`, for `j ∈ ℚ`, a multiplicative system of powers
of `w(1) = φ(u)`, such that `‖φ(a) w(j)‖ ≤ C c ^ j ‖a‖`. Then `φ` extends to the continuous ring
homomorphism `L⟨u ^ ℚ⟩ → E` which sends `u ^ j` to `w(j)`. -/
noncomputable def lift : D →+* E :=
  Completion.extensionHom
    ((liftNCRingHom φ w fun _ _ ↦ .all _ _).comp (equiv hc hu : R →+* L[ℚ])) <|
    AddMonoidHomClass.continuous_of_bound _ (max C 0) fun x ↦ by
      rw [norm_def]
      exact norm_liftNCRingHom_le hc hu φ w hw hC _

/-- The homomorphism `TauCeti.RationalPowersCompletion.lift` is continuous. -/
@[fun_prop]
theorem continuous_lift : Continuous (lift hc hu φ w hw hC) :=
  -- Mathlib states this only for `Completion.extension`, the function underlying `extensionHom`
  Completion.continuous_extension

/-- The homomorphism `TauCeti.RationalPowersCompletion.lift` extends `φ`. -/
@[simp]
theorem lift_algebraMap (a : L) : lift hc hu φ w hw hC (algebraMap L D a) = φ a := by
  rw [lift, Completion.algebraMap_def, Completion.extensionHom_coe]
  simp

/-- The homomorphism `TauCeti.RationalPowersCompletion.lift` sends `u ^ j` to `w(j)`. -/
@[simp]
theorem lift_power (j : ℚ) : lift hc hu φ w hw hC (power hc hu j) = w (.ofAdd j) := by
  rw [lift, ← coe_equiv_symm_single_one, Completion.extensionHom_coe]
  simp

end Lift

section Coeff

private theorem norm_component_le (j : ℚ) (x : R) :
    ‖(component u j ∘ₗ (equiv hc hu).toLinearMap) x‖ ≤ (c ^ (j : ℝ))⁻¹ * ‖x‖ := by
  rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  simpa [norm_def] using rpow_mul_norm_component_le_seminorm hc hu j (equiv hc hu x)

variable [CompleteSpace L] [T0Space L]

/-- The coefficient of `u ^ j`: the continuous `L`-linear map which sends `∑ aᵢ u ^ i` to
`∑_{n ∈ ℤ} a_{j + n} uⁿ`. -/
noncomputable def coeff (j : ℚ) : D →L[L] L :=
  ((component u j ∘ₗ (equiv hc hu).toLinearMap).mkContinuous (c ^ (j : ℝ))⁻¹
    (norm_component_le hc hu j)).fromCompletion

/-- On a polynomial with rational exponents, the coefficient of `u ^ j` is the coefficient of
`T ^ j` modulo `T = u`. -/
@[simp]
theorem coeff_coe (j : ℚ) (x : R) : coeff hc hu j x = component u j (equiv hc hu x) := by
  simp [coeff]

/-- The coefficient of `u ^ j` is bounded by `c ^ (-j)` times the norm. -/
theorem rpow_mul_norm_coeff_le (j : ℚ) (x : D) : c ^ (j : ℝ) * ‖coeff hc hu j x‖ ≤ ‖x‖ := by
  rw [← le_div_iff₀' (by positivity), div_eq_inv_mul, coeff]
  exact ContinuousLinearMap.norm_fromCompletion_apply_le _ (norm_component_le hc hu j) x

/-- The coefficient maps are `L`-linear, where `L` acts through the structure map. -/
@[simp]
theorem coeff_algebraMap_mul (j : ℚ) (a : L) (x : D) :
    coeff hc hu j (algebraMap L D a * x) = a * coeff hc hu j x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **The norm is determined by the coefficients**: it is the supremum over `j ∈ ℚ` of `c ^ j` times
the norm of the coefficient of `u ^ j`. -/
theorem norm_eq_iSup_coeff (x : D) : ‖x‖ = ⨆ j : ℚ, c ^ (j : ℝ) * ‖coeff hc hu j x‖ := by
  have hbdd : BddAbove (Set.range fun j : ℚ ↦ c ^ (j : ℝ) * ‖coeff hc hu j x‖) :=
    ⟨‖x‖, Set.forall_mem_range.mpr fun j ↦ rpow_mul_norm_coeff_le hc hu j x⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ciSup_le fun j ↦ rpow_mul_norm_coeff_le hc hu j x)
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x (half_pos hε)
  rw [dist_eq_norm] at hy
  -- the norm of `y` is the supremum for its coefficients, which are close to those of `x`
  have hy' : ‖(y : D)‖ ≤ (⨆ j : ℚ, c ^ (j : ℝ) * ‖coeff hc hu j x‖) + ε / 2 := by
    rw [Completion.norm_coe, norm_def, seminorm_apply]
    refine ciSup_le fun j ↦ ?_
    rw [← coeff_coe, ← sub_sub_cancel x (y : D), map_sub]
    grw [norm_sub_le, mul_add]
    exact add_le_add (le_ciSup hbdd j) ((rpow_mul_norm_coeff_le hc hu j _).trans hy.le)
  calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ε / 2 + ((⨆ j : ℚ, c ^ (j : ℝ) * ‖coeff hc hu j x‖) + ε / 2) := by
      grw [norm_add_le, hy, hy']
    _ = _ := by ring

/-- **An element of `L⟨u ^ ℚ⟩` is determined by its coefficients.** -/
theorem ext_coeff {x y : D} (h : ∀ j, coeff hc hu j x = coeff hc hu j y) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero, norm_eq_iSup_coeff]
  simp [h]

/-- Multiplication by `u ^ i` shifts the coefficients by `i`. -/
@[simp]
theorem coeff_power_mul (j i : ℚ) (x : D) :
    coeff hc hu j (power hc hu i * x) = coeff hc hu (j - i) x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [← coe_equiv_symm_single_one, ← Completion.coe_mul, coeff_coe, coeff_coe, map_mul,
      AlgEquiv.apply_symm_apply, component_single_mul, one_mul]

/-- The coefficients are periodic up to powers of `u`. -/
theorem coeff_sub_intCast (j : ℚ) (n : ℤ) (x : D) :
    coeff hc hu (j - n) x = ((u ^ n : Lˣ) : L) * coeff hc hu j x := by
  rw [← coeff_power_mul, power_intCast, coeff_algebraMap_mul]

/-- The coefficient of `u ^ 0` in `1` is `1`. -/
@[simp]
theorem coeff_zero_one : coeff hc hu 0 1 = 1 := by
  rw [← Completion.coe_one, coeff_coe, map_one, one_def, component_single_self]

/-- The coefficient of `u ^ j` in `u ^ j` is `1`. -/
@[simp]
theorem coeff_power_self (j : ℚ) : coeff hc hu j (power hc hu j) = 1 := by
  simpa using coeff_power_mul hc hu j j 1

/-- The coefficient of `u ^ j` in `u ^ (j + n)`, for an integer `n`, is the power `u ^ n` in `L`. -/
@[simp]
theorem coeff_power_add_intCast (j : ℚ) (n : ℤ) :
    coeff hc hu j (power hc hu (j + n)) = ((u ^ n : Lˣ) : L) := by
  rw [← coe_equiv_symm_single_one, coeff_coe, AlgEquiv.apply_symm_apply, component_single_eq]
  simp [intPow]

/-- The coefficient of `u ^ j` in `u ^ i` vanishes unless `i - j` is an integer. -/
@[simp]
theorem coeff_power_of_fract_ne_zero {i j : ℚ} (h : Int.fract (i - j) ≠ 0) :
    coeff hc hu j (power hc hu i) = 0 := by
  rw [← coe_equiv_symm_single_one, coeff_coe, AlgEquiv.apply_symm_apply, component_single_eq]
  simp [intPow, h]

/-- **The coefficient of `u ^ 0` is a retraction of the structure map of `L`.** -/
@[simp]
theorem coeff_zero_algebraMap (a : L) : coeff hc hu 0 (algebraMap L D a) = a := by
  simpa using coeff_algebraMap_mul hc hu 0 a 1

end Coeff

end RationalPowersCompletion

end Ring

end TauCeti
