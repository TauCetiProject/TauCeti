/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.Operator

/-!
# The even part of the Griess algebra

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on the rational space `300_x ⊕ 98280_x ⊕ 98304_x` of dimension `196884`, which
carries the Griess algebra, a commutative nonassociative algebra with an invariant form. The
central involution `x_{-1}` of `G_x0` acts trivially on the first two summands and by `-1` on
the third, and the product of two vectors of `300_x ⊕ 98280_x` lies again in this sum. This file
constructs the algebra `300_x ⊕ 98280_x`, the *even part* of the Griess algebra, by Conway's
formulas: its product, its invariant form, its identity, and the axes of the involutions `x_r`
of the Monster, which all lie in it.

The summand `300_x` is the symmetric square of the rational space of the Leech lattice `Λ`. It is
realized here as the space of the endomorphisms that are self-adjoint for the form `B` of the
lattice, the square `v ⊗ v` of a vector being the operator `x ↦ B(v, x) v`. The summand
`98280_x` is the module `TauCeti.BinaryGolay.shortModule`, with Conway's vector `X_r`
(`TauCeti.BinaryGolay.shortVector`) for each short element `r` of Conway's group `Q_x` and
`X_{x_{-1} r} = -X_r`. A short element `r` lies above the class modulo `2Λ` of a minimal vector
`λ_r` of the Leech lattice. The vector `λ_r` is determined up to sign, so the operator
`λ_r ⊗ λ_r` is determined by `r` (`TauCeti.BinaryGolay.shortOperator`); it has trace `4`, the
norm of `λ_r`.

The product `TauCeti.BinaryGolay.griessEvenMul` is the commutative bilinear map with

* `A * B = 2 (A B + B A)` for self-adjoint endomorphisms `A` and `B`;
* `A * X_r = tr(A (λ_r ⊗ λ_r)) X_r`, where `tr(A (λ_r ⊗ λ_r)) = B(λ_r, A λ_r)`;
* `X_r * X_r = λ_r ⊗ λ_r`;
* `X_r * X_s = X_{r s}` when `r s` is short, and `X_r * X_s = 0` when `r s` is not short and `s`
  is neither `r` nor `x_{-1} r`.

The form `TauCeti.BinaryGolay.griessEvenForm` is `(A, B) = tr(A B)` on `300_x`, makes Conway's
vectors `X_r` of norm `1` with `X_r` orthogonal to `X_s` unless `s` is `r` or `x_{-1} r`, and
makes the two summands orthogonal. It is invariant: `(a * b, c) = (a, b * c)`
(`TauCeti.BinaryGolay.griessEvenForm_griessEvenMul`). The identity of the algebra is the identity
endomorphism divided by `4`, of norm `3 / 2`.

The *axis* of a short element `r` is the vector `v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r`
(`TauCeti.BinaryGolay.griessAxis`), which the Monster attaches to its involution `x_r`. It
satisfies `v * v = 16 v` and `(v, v) = 8`
(`TauCeti.BinaryGolay.griessEvenMul_griessAxis_self`,
`TauCeti.BinaryGolay.griessEvenForm_griessAxis_self`): the vector `v / 16` is an idempotent of
the Griess algebra.

The elements of `98280_x` are functions on `Q_x`, and the product and the form are written with
sums over `Q_x`: the product of two functions `f` and `g` has the component
`1 / 2 ∑ f(s) g(s) (λ_s ⊗ λ_s)` in `300_x`, and its component in `98280_x` is half the
convolution `t ↦ ∑ f(r) g(r⁻¹ t)` restricted to the short elements. The definitions therefore
take a `Fintype` instance on `Q_x`.

## Main definitions

* `TauCeti.BinaryGolay.shortOperator`: the operator `λ_r ⊗ λ_r` of an element `r` of `Q_x`.
* `TauCeti.BinaryGolay.GriessEven`: the space `300_x ⊕ 98280_x`.
* `TauCeti.BinaryGolay.griessEvenMul`: the product of the even part of the Griess algebra.
* `TauCeti.BinaryGolay.griessEvenForm`: the invariant form.
* `TauCeti.BinaryGolay.griessEvenOne`: the identity.
* `TauCeti.BinaryGolay.griessAxis`: the axis of a short element.

## Main results

* `TauCeti.BinaryGolay.griessEvenMul_comm`: the product is commutative.
* `TauCeti.BinaryGolay.griessEvenForm_griessEvenMul`: the form is invariant.
* `TauCeti.BinaryGolay.griessEvenMul_griessEvenOne_left`: the identity.
* `TauCeti.BinaryGolay.coe_fst_griessEvenMul_operator_operator`,
  `TauCeti.BinaryGolay.griessEvenMul_operator_shortVector`,
  `TauCeti.BinaryGolay.griessEvenMul_shortVector_self`,
  `TauCeti.BinaryGolay.griessEvenMul_shortVector_shortVector`,
  `TauCeti.BinaryGolay.griessEvenMul_shortVector_shortVector_of_notMem`: the products `A * B`,
  `A * X_r`, `X_r * X_r` and `X_r * X_s`.
* `TauCeti.BinaryGolay.griessEvenMul_griessAxis_self`,
  `TauCeti.BinaryGolay.griessEvenForm_griessAxis_self`: an axis `v` satisfies `v * v = 16 v` and
  `(v, v) = 8`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §12.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1, Definition 2.3 and Lemma 2.4.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable {θ : LoopFactorSet code}

/-! ### The operators of the short elements -/

variable (θ) in
/-- **The operator `λ_r ⊗ λ_r` of an element `r` of Conway's group `Q_x`**, a vector of the
summand `300_x` of the Griess algebra: for a short element `r` it is the self-adjoint
endomorphism `x ↦ B(v, x) v` of the rational space of the Leech lattice, for `B` the form of the
lattice and `v` a minimal vector whose class modulo `2Λ` is the image of `r`. The two such
vectors `v` and `-v` give the same operator. The operator of an element that is not short is
zero. -/
def shortOperator (x : DiagonalExtension θ) : leechLattice.form.selfAdjointSubmodule :=
  ⟨leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd,
    leechLattice.isSelfAdjoint_normClassOperator 4 _⟩

/-- The operator of an element of `Q_x` is the operator of its class in the Leech lattice
modulo two. -/
theorem coe_shortOperator (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd :=
  (rfl)

/-- The operator of an element of `Q_x` that is not short is zero. -/
theorem shortOperator_of_notMem {x : DiagonalExtension θ} (hx : x ∉ shortElements θ) :
    shortOperator θ x = 0 :=
  Subtype.ext (IntegralLattice.normClassOperator_of_notMem (mem_shortElements_iff.not.mp hx))

/-- The operators of `r` and of `x_{-1} * r` are equal: the two elements have the same image in
the Leech lattice modulo two. -/
@[simp]
theorem shortOperator_ofLoop_neg_one_mul (x : DiagonalExtension θ) :
    shortOperator θ (DiagonalExtension.ofLoop (-1) * x) = shortOperator θ x :=
  Subtype.ext <| by
    rw [coe_shortOperator, coe_shortOperator, (leechModTwoHom_eq_iff θ).mpr (Or.inr rfl)]

/-- The square of the operator `λ_r ⊗ λ_r` is four times the operator: a minimal vector of the
Leech lattice has norm `4`. -/
theorem shortOperator_mul_self (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x =
      (4 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) :=
  leechLattice.normClassOperator_mul_self 4 _

/-- The operator `λ_r ⊗ λ_r` of a short element has trace `4`. -/
theorem trace_shortOperator {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (shortOperator θ x) = 4 :=
  IntegralLattice.trace_normClassOperator (mem_shortElements_iff.mp hx)

/-- The trace of the square of the operator `λ_r ⊗ λ_r` of a short element is `16`. -/
theorem trace_shortOperator_mul_self {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x) = 16 := by
  rw [shortOperator_mul_self, map_smul, trace_shortOperator hx]
  norm_num

/-- The operator of an element `r` of `Q_x` is `x ↦ B(v, x) v` for every minimal vector `v` of
the Leech lattice whose class modulo `2Λ` is the image of `r`. -/
theorem coe_shortOperator_eq_smulRight {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      (leechLattice.form (v : Fin 24 → ℚ)).smulRight (v : Fin 24 → ℚ) := by
  rw [coe_shortOperator, h, IntegralLattice.normClassOperator_mk (fun z hz ↦ by
    linarith [four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)]) hv]

/-- The trace of the product of an endomorphism `A` with the operator `λ_r ⊗ λ_r` is
`B(v, A v)`, for a minimal vector `v` of the Leech lattice whose class modulo `2Λ` is the image
of `r`. -/
theorem trace_mul_shortOperator {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v)
    (A : Module.End ℚ (Fin 24 → ℚ)) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ x) =
      leechLattice.form (v : Fin 24 → ℚ) (A v) := by
  rw [coe_shortOperator, h, IntegralLattice.trace_mul_normClassOperator_mk (fun z hz ↦ by
    linarith [four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)]) hv]

/-! ### The product -/

variable (θ) in
/-- **The even part of the Griess algebra**: the sum `300_x ⊕ 98280_x` of the self-adjoint
endomorphisms of the rational space of the Leech lattice and the module of the short elements of
Conway's group `Q_x`. -/
abbrev GriessEven : Type :=
  leechLattice.form.selfAdjointSubmodule × shortModule ℚ θ

variable (θ) in
/-- **The identity of the Griess algebra**: the identity endomorphism of the rational space of
the Leech lattice divided by `4`, a vector of the summand `300_x`. -/
def griessEvenOne : GriessEven θ :=
  (⟨(1 / 4 : ℚ) • 1, Submodule.smul_mem _ _ LinearMap.isAdjointPair_one⟩, 0)

/-- The component in `300_x` of the identity of the Griess algebra is the identity endomorphism
divided by `4`. -/
@[simp]
theorem coe_fst_griessEvenOne :
    ((griessEvenOne θ).1 : Module.End ℚ (Fin 24 → ℚ)) = (1 / 4 : ℚ) • 1 :=
  (rfl)

/-- The component in `98280_x` of the identity of the Griess algebra is zero. -/
@[simp]
theorem snd_griessEvenOne : (griessEvenOne θ).2 = 0 :=
  (rfl)

variable [Fintype (DiagonalExtension θ)]

/-- The convolution of two functions of `98280_x` at a short element `t` does not depend on the
order of the functions. -/
private theorem sum_mul_apply_inv_mul_comm {f g : DiagonalExtension θ → ℚ}
    (hf : f ∈ shortModule ℚ θ) (hg : g ∈ shortModule ℚ θ) {t : DiagonalExtension θ}
    (ht : t ∈ shortElements θ) :
    ∑ r, f r * g (r⁻¹ * t) = ∑ r, g r * f (r⁻¹ * t) := by
  rw [← Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulLeft t)) fun r ↦ g r * f (r⁻¹ * t)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (t * r⁻¹)⁻¹ * t = r := by group
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, h1]
  by_cases hr : r ∈ shortElements θ
  · rw [apply_mul_comm_of_mem_shortModule hg (inv_mem_shortElements_iff.mpr hr) ht, mul_comm]
  · rw [apply_eq_zero_of_mem_oddSupported hf hr, zero_mul, mul_zero]

/-- The convolution of two functions, the second in `98280_x`, changes sign under multiplication
of its argument by the central element `x_{-1}`. -/
private theorem sum_mul_apply_inv_mul_ofLoop_neg_one_mul (f : DiagonalExtension θ → ℚ)
    {g : DiagonalExtension θ → ℚ} (hg : g ∈ shortModule ℚ θ) (t : DiagonalExtension θ) :
    ∑ r, f r * g (r⁻¹ * (DiagonalExtension.ofLoop (-1) * t)) = -∑ r, f r * g (r⁻¹ * t) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc : r⁻¹ * (DiagonalExtension.ofLoop (-1) * t) =
      DiagonalExtension.ofLoop (-1) * (r⁻¹ * t) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp DiagonalExtension.ofLoop_neg_one_mem_center,
      mul_assoc]
  rw [hc, apply_map_of_mem_oddSupported hg, mul_neg]

/-- The component in `300_x` of the product of two vectors of the even part of the Griess
algebra. -/
private def mulOperator (a b : GriessEven θ) : Module.End ℚ (Fin 24 → ℚ) :=
  (2 : ℚ) • ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1 + b.1 * a.1) +
    (1 / 2 : ℚ) • ∑ s, ((a.2 : DiagonalExtension θ → ℚ) s * (b.2 : DiagonalExtension θ → ℚ) s) •
      (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ))

/-- The component in `98280_x` of the product of two vectors of the even part of the Griess
algebra. -/
private def mulFunction (a b : GriessEven θ) (t : DiagonalExtension θ) : ℚ :=
  LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) * (b.2 : DiagonalExtension θ → ℚ) t +
    LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) * (a.2 : DiagonalExtension θ → ℚ) t +
    1 / 2 * (shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
      (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t

private theorem mulOperator_mem (a b : GriessEven θ) :
    mulOperator a b ∈ leechLattice.form.selfAdjointSubmodule := by
  have ha := (LinearMap.mem_selfAdjointSubmodule _).mp a.1.property
  have hb := (LinearMap.mem_selfAdjointSubmodule _).mp b.1.property
  refine add_mem (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ (sum_mem fun s _ ↦ Submodule.smul_mem _ _ (shortOperator θ s).property))
  refine (LinearMap.mem_selfAdjointSubmodule _).mpr fun x y ↦ ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add]
  rw [ha, hb, hb, ha, add_comm]

private theorem mulFunction_mem (a b : GriessEven θ) : mulFunction a b ∈ shortModule ℚ θ := by
  refine mem_oddSupported_iff.mpr ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hind : (shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
          (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) (DiagonalExtension.ofLoop (-1) * t) =
        -(shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
          (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t := by
      by_cases ht : t ∈ shortElements θ
      · rw [Set.indicator_of_mem (ofLoop_neg_one_mul_mem_shortElements_iff.mpr ht),
          Set.indicator_of_mem ht, sum_mul_apply_inv_mul_ofLoop_neg_one_mul _ b.2.property]
      · rw [Set.indicator_of_notMem (ofLoop_neg_one_mul_mem_shortElements_iff.not.mpr ht),
          Set.indicator_of_notMem ht, neg_zero]
    rw [mulFunction, mulFunction, hind, shortOperator_ofLoop_neg_one_mul,
      apply_map_of_mem_oddSupported a.2.property, apply_map_of_mem_oddSupported b.2.property]
    ring
  · rw [mulFunction, Set.indicator_of_notMem ht, apply_eq_zero_of_mem_oddSupported a.2.property ht,
      apply_eq_zero_of_mem_oddSupported b.2.property ht]
    ring

private theorem mulOperator_comm (a b : GriessEven θ) : mulOperator a b = mulOperator b a := by
  simp only [mulOperator, add_comm, mul_comm]

private theorem mulFunction_comm (a b : GriessEven θ) : mulFunction a b = mulFunction b a := by
  funext t
  have hind : (shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
        (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t =
      (shortElements θ).indicator (fun t ↦ ∑ r, (b.2 : DiagonalExtension θ → ℚ) r *
        (a.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t := by
    by_cases ht : t ∈ shortElements θ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        sum_mul_apply_inv_mul_comm a.2.property b.2.property ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  rw [mulFunction, mulFunction, hind]
  ring

private theorem mulOperator_add_left (a a' b : GriessEven θ) :
    mulOperator (a + a') b = mulOperator a b + mulOperator a' b := by
  simp only [mulOperator, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_mul,
    mul_add, Finset.sum_add_distrib, add_smul, smul_add]
  abel

private theorem mulOperator_smul_left (c : ℚ) (a b : GriessEven θ) :
    mulOperator (c • a) b = c • mulOperator a b := by
  simp only [mulOperator, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul, mul_assoc,
    mul_left_comm c]
  rw [mul_comm 2 c]

private theorem mulFunction_add_left (a a' b : GriessEven θ) :
    mulFunction (a + a') b = mulFunction a b + mulFunction a' b := by
  funext t
  by_cases ht : t ∈ shortElements θ <;>
    simp [mulFunction, ht, add_mul, Finset.sum_add_distrib] <;> ring

private theorem mulFunction_smul_left (c : ℚ) (a b : GriessEven θ) :
    mulFunction (c • a) b = c • mulFunction a b := by
  funext t
  by_cases ht : t ∈ shortElements θ <;>
    simp [mulFunction, ht, mul_assoc, ← Finset.mul_sum] <;> ring

/-- The product of two vectors of the even part of the Griess algebra, as a function. -/
private def mulAux (a b : GriessEven θ) : GriessEven θ :=
  (⟨mulOperator a b, mulOperator_mem a b⟩, ⟨mulFunction a b, mulFunction_mem a b⟩)

private theorem mulAux_comm (a b : GriessEven θ) : mulAux a b = mulAux b a :=
  Prod.ext (Subtype.ext (mulOperator_comm a b)) (Subtype.ext (mulFunction_comm a b))

private theorem mulAux_add_left (a a' b : GriessEven θ) :
    mulAux (a + a') b = mulAux a b + mulAux a' b :=
  Prod.ext (Subtype.ext (mulOperator_add_left a a' b)) (Subtype.ext (mulFunction_add_left a a' b))

private theorem mulAux_smul_left (c : ℚ) (a b : GriessEven θ) :
    mulAux (c • a) b = c • mulAux a b :=
  Prod.ext (Subtype.ext (mulOperator_smul_left c a b)) (Subtype.ext (mulFunction_smul_left c a b))

variable (θ) in
/-- **The product of the even part `300_x ⊕ 98280_x` of the Griess algebra**, as a bilinear map.
For self-adjoint endomorphisms `A`, `B` and Conway's vectors `X_r`, `X_s` of short elements it
is given by `A * B = 2 (A B + B A)`, `A * X_r = tr(A (λ_r ⊗ λ_r)) X_r`,
`X_r * X_r = λ_r ⊗ λ_r` and `X_r * X_s = X_{r s}` when `r s` is short, while `X_r * X_s = 0` when
`r s` is not short and `s` is neither `r` nor `x_{-1} r`. -/
def griessEvenMul : GriessEven θ →ₗ[ℚ] GriessEven θ →ₗ[ℚ] GriessEven θ :=
  LinearMap.mk₂ ℚ mulAux mulAux_add_left mulAux_smul_left
    (fun a b b' ↦ by rw [mulAux_comm, mulAux_add_left, mulAux_comm b, mulAux_comm b'])
    (fun c a b ↦ by rw [mulAux_comm, mulAux_smul_left, mulAux_comm b])

/-- The component in `300_x` of a product in the even part of the Griess algebra: for
`a = (A, f)` and `b = (B, g)` it is `2 (A B + B A) + 1 / 2 ∑ f(s) g(s) (λ_s ⊗ λ_s)`, the sum over
the elements `s` of `Q_x`. -/
theorem coe_fst_griessEvenMul (a b : GriessEven θ) :
    ((griessEvenMul θ a b).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (2 : ℚ) • ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1 + b.1 * a.1) +
        (1 / 2 : ℚ) • ∑ s, ((a.2 : DiagonalExtension θ → ℚ) s *
          (b.2 : DiagonalExtension θ → ℚ) s) • (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ)) :=
  (rfl)

/-- The component in `98280_x` of a product in the even part of the Griess algebra: for
`a = (A, f)` and `b = (B, g)` its value at `t` is
`tr(A (λ_t ⊗ λ_t)) g(t) + tr(B (λ_t ⊗ λ_t)) f(t)` plus, when `t` is short, half the convolution
`∑ f(r) g(r⁻¹ t)` over the elements `r` of `Q_x`. -/
theorem snd_griessEvenMul_apply (a b : GriessEven θ) (t : DiagonalExtension θ) :
    ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ) t =
      LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          (b.2 : DiagonalExtension θ → ℚ) t +
        LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) *
          (a.2 : DiagonalExtension θ → ℚ) t +
        1 / 2 * (shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
          (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t :=
  (rfl)

/-- **The product of the even part of the Griess algebra is commutative.** -/
theorem griessEvenMul_comm (a b : GriessEven θ) : griessEvenMul θ a b = griessEvenMul θ b a :=
  mulAux_comm a b

/-! ### The invariant form -/

variable (θ) in
/-- **The invariant form of the even part of the Griess algebra**: for `a = (A, f)` and
`b = (B, g)` it is `tr(A B) + 1 / 2 ∑ f(s) g(s)`, the sum over the elements `s` of `Q_x`.
Conway's vectors `X_r` have norm `1` and the operators `λ_r ⊗ λ_r` have norm `16`. -/
def griessEvenForm : LinearMap.BilinForm ℚ (GriessEven θ) :=
  LinearMap.mk₂ ℚ
    (fun a b ↦ LinearMap.trace ℚ (Fin 24 → ℚ) ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1) +
      1 / 2 * ∑ s, (a.2 : DiagonalExtension θ → ℚ) s * (b.2 : DiagonalExtension θ → ℚ) s)
    (fun a a' b ↦ by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun c a b ↦ by simp [mul_assoc, ← Finset.mul_sum]; ring)
    (fun a b b' ↦ by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun c a b ↦ by simp [mul_left_comm, ← Finset.mul_sum]; ring)

/-- The invariant form of the even part of the Griess algebra: for `a = (A, f)` and
`b = (B, g)` it is `tr(A B) + 1 / 2 ∑ f(s) g(s)`. -/
theorem griessEvenForm_apply (a b : GriessEven θ) :
    griessEvenForm θ a b =
      LinearMap.trace ℚ (Fin 24 → ℚ) ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1) +
        1 / 2 * ∑ s, (a.2 : DiagonalExtension θ → ℚ) s * (b.2 : DiagonalExtension θ → ℚ) s :=
  (rfl)

variable (θ) in
/-- The invariant form of the even part of the Griess algebra is symmetric. -/
theorem isSymm_griessEvenForm : (griessEvenForm θ).IsSymm :=
  ⟨fun a b ↦ by
    rw [griessEvenForm_apply, griessEvenForm_apply, LinearMap.trace_mul_comm]
    simp only [mul_comm]⟩

/-- The trace of the product of an endomorphism with a combination of the operators
`λ_s ⊗ λ_s`. -/
private theorem trace_mul_sum_smul_shortOperator (C : Module.End ℚ (Fin 24 → ℚ))
    (w : DiagonalExtension θ → ℚ) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
        (C * ∑ s, w s • (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ))) =
      ∑ s, w s * LinearMap.trace ℚ (Fin 24 → ℚ) (C * shortOperator θ s) := by
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

/-- The convolution term of the form of a product: for functions `f`, `h` of `98280_x` the sum
of `(f * g)(t) h(t)` equals the sum of `f(t) (g * h)(t)`, for the convolution `*` restricted to
the short elements. -/
private theorem sum_indicator_sum_mul_apply_inv_mul {f h : DiagonalExtension θ → ℚ}
    (hf : f ∈ shortModule ℚ θ) (hh : h ∈ shortModule ℚ θ) (g : DiagonalExtension θ → ℚ) :
    ∑ t, (shortElements θ).indicator (fun t ↦ ∑ r, f r * g (r⁻¹ * t)) t * h t =
      ∑ t, f t * (shortElements θ).indicator (fun t ↦ ∑ r, g r * h (r⁻¹ * t)) t := by
  have hl (t : DiagonalExtension θ) :
      (shortElements θ).indicator (fun t ↦ ∑ r, f r * g (r⁻¹ * t)) t * h t =
        (∑ r, f r * g (r⁻¹ * t)) * h t := by
    by_cases ht : t ∈ shortElements θ
    · rw [Set.indicator_of_mem ht]
    · rw [apply_eq_zero_of_mem_oddSupported hh ht, mul_zero, mul_zero]
  have hr (t : DiagonalExtension θ) :
      f t * (shortElements θ).indicator (fun t ↦ ∑ r, g r * h (r⁻¹ * t)) t =
        f t * ∑ r, g r * h (r⁻¹ * t) := by
    by_cases ht : t ∈ shortElements θ
    · rw [Set.indicator_of_mem ht]
    · rw [apply_eq_zero_of_mem_oddSupported hf ht, zero_mul, zero_mul]
  simp only [hl, hr, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r ∈ shortElements θ
  · rw [← Equiv.sum_comp (Equiv.mulLeft r⁻¹) fun u ↦ f r * (g u * h (u⁻¹ * r))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : (r⁻¹ * t)⁻¹ * r = t⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_self_of_mem_shortElements hr, mul_one]
    rw [Equiv.coe_mulLeft, h1, apply_inv_of_mem_shortModule hh, mul_assoc]
  · simp [apply_eq_zero_of_mem_oddSupported hf hr]

/-- **The form of the even part of the Griess algebra is invariant**: `(a * b, c) = (a, b * c)`,
so that the multiplication by a vector is a self-adjoint operator. -/
theorem griessEvenForm_griessEvenMul (a b c : GriessEven θ) :
    griessEvenForm θ (griessEvenMul θ a b) c = griessEvenForm θ a (griessEvenMul θ b c) := by
  obtain ⟨⟨A, hA⟩, ⟨f, hf⟩⟩ := a
  obtain ⟨⟨B, hB⟩, ⟨g, hg⟩⟩ := b
  obtain ⟨⟨C, hC⟩, ⟨h, hh⟩⟩ := c
  have hL := trace_mul_sum_smul_shortOperator C fun s ↦ f s * g s
  have hR := trace_mul_sum_smul_shortOperator A fun s ↦ g s * h s
  have h3 : LinearMap.trace ℚ (Fin 24 → ℚ) (C * (B * A)) =
      LinearMap.trace ℚ (Fin 24 → ℚ) (A * (C * B)) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm]
  have h4 : LinearMap.trace ℚ (Fin 24 → ℚ) (C * (A * B)) =
      LinearMap.trace ℚ (Fin 24 → ℚ) (A * (B * C)) := by
    rw [LinearMap.trace_mul_comm, mul_assoc]
  have hconv := sum_indicator_sum_mul_apply_inv_mul hf hh g
  rw [griessEvenForm_apply, griessEvenForm_apply, LinearMap.trace_mul_comm]
  simp only [coe_fst_griessEvenMul, snd_griessEvenMul_apply, mul_add, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, hL, hR, h3, h4, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_assoc, mul_comm (LinearMap.trace ℚ (Fin 24 → ℚ) _), mul_left_comm (f _) (1 / 2 : ℚ)]
  rw [hconv]
  ring

/-! ### The identity -/

/-- **The vector `TauCeti.BinaryGolay.griessEvenOne` is an identity** for the product of the even
part of the Griess algebra. -/
@[simp]
theorem griessEvenMul_griessEvenOne_left (a : GriessEven θ) :
    griessEvenMul θ (griessEvenOne θ) a = a := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul]
    simp [coe_fst_griessEvenOne, snd_griessEvenOne, ← two_smul ℚ, smul_smul]
    norm_num
  · rw [snd_griessEvenMul_apply]
    by_cases ht : t ∈ shortElements θ
    · simp [coe_fst_griessEvenOne, snd_griessEvenOne, trace_shortOperator ht]
    · simp [coe_fst_griessEvenOne, snd_griessEvenOne, ht,
        apply_eq_zero_of_mem_oddSupported a.2.property ht]

/-- The vector `TauCeti.BinaryGolay.griessEvenOne` is an identity for the product of the even part
of the Griess algebra, on the right. -/
@[simp]
theorem griessEvenMul_griessEvenOne_right (a : GriessEven θ) :
    griessEvenMul θ a (griessEvenOne θ) = a := by
  rw [griessEvenMul_comm, griessEvenMul_griessEvenOne_left]

/-- The identity of the Griess algebra has norm `3 / 2`. -/
@[simp]
theorem griessEvenForm_griessEvenOne_self :
    griessEvenForm θ (griessEvenOne θ) (griessEvenOne θ) = 3 / 2 := by
  rw [griessEvenForm_apply]
  simp [coe_fst_griessEvenOne, snd_griessEvenOne, LinearMap.trace_one]
  norm_num

/-! ### Products of the operators and of Conway's vectors -/

/-- The product of two self-adjoint endomorphisms `A` and `B` in the Griess algebra has the
component `2 (A B + B A)` in `300_x`. -/
theorem coe_fst_griessEvenMul_operator_operator (A B : leechLattice.form.selfAdjointSubmodule) :
    ((griessEvenMul θ (A, 0) (B, 0)).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (2 : ℚ) • ((A : Module.End ℚ (Fin 24 → ℚ)) * B + B * A) := by
  rw [coe_fst_griessEvenMul]
  simp

/-- The product of two self-adjoint endomorphisms in the Griess algebra has no component in
`98280_x`. -/
theorem snd_griessEvenMul_operator_operator (A B : leechLattice.form.selfAdjointSubmodule) :
    (griessEvenMul θ (A, 0) (B, 0)).2 = 0 := by
  refine Subtype.ext (funext fun t ↦ ?_)
  rw [snd_griessEvenMul_apply]
  simp

/-- The square of the operator `λ_r ⊗ λ_r` in the Griess algebra is `16 (λ_r ⊗ λ_r)`. -/
@[simp]
theorem griessEvenMul_shortOperator_self (x : DiagonalExtension θ) :
    griessEvenMul θ (shortOperator θ x, 0) (shortOperator θ x, 0) =
      ((16 : ℚ) • shortOperator θ x, 0) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul, shortOperator_mul_self]
    simp [← two_smul ℚ, smul_smul]
    norm_num
  · rw [snd_griessEvenMul_apply]
    simp

variable [DecidableEq (DiagonalExtension θ)]

/-- The product of a self-adjoint endomorphism `A` with Conway's vector `X_r` is
`tr(A (λ_r ⊗ λ_r)) X_r`. -/
theorem griessEvenMul_operator_shortVector (A : leechLattice.form.selfAdjointSubmodule)
    (r : shortElements θ) :
    griessEvenMul θ (A, 0) (0, shortVector ℚ θ r) =
      (0, LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ r) • shortVector ℚ θ r) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul]
    simp
  · rw [snd_griessEvenMul_apply]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : t = r
    · simp [h1]
    by_cases h2 : t = DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ)
    · simp [h2]
    · have h0 : (shortVector ℚ θ r : DiagonalExtension θ → ℚ) t = 0 := by
        rw [coe_shortVector, oddSingle_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
          sub_zero]
      simp [h0]

/-- The component in `300_x` of the product of Conway's vectors `X_r` and `X_s` is
`X_s(r) (λ_r ⊗ λ_r)`: it is `λ_r ⊗ λ_r` for `s = r`, its negative for `s = x_{-1} r`, and zero
otherwise. -/
theorem coe_fst_griessEvenMul_shortVector_shortVector (r s : shortElements θ) :
    ((griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s)).1 :
        Module.End ℚ (Fin 24 → ℚ)) =
      (shortVector ℚ θ s : DiagonalExtension θ → ℚ) r •
        (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) := by
  have hs := apply_map_of_mem_oddSupported (shortVector ℚ θ s).property (r : DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) fun u ↦ (shortVector ℚ θ s : DiagonalExtension θ → ℚ) u •
      (shortOperator θ u : Module.End ℚ (Fin 24 → ℚ))
  simp only [hs, shortOperator_ofLoop_neg_one_mul, one_smul] at hsum
  rw [coe_fst_griessEvenMul]
  simp only [ZeroMemClass.coe_zero, mul_zero, add_zero, smul_zero, zero_add, mul_smul,
    coe_shortVector r, hsum]
  module

omit [Fintype (DiagonalExtension θ)] in
/-- The values of Conway's vector `X_s` at the translates `r⁻¹ t` are the values at `t` of the
function with value `1` at `r s` and `-1` at `x_{-1} r s`. -/
private theorem oddSingle_apply_inv_mul (r s t : DiagonalExtension θ) :
    oddSingle (DiagonalExtension.ofLoop (-1) * ·) s (1 : ℚ) (r⁻¹ * t) =
      oddSingle (DiagonalExtension.ofLoop (-1) * ·) (r * s) 1 t := by
  have hc : DiagonalExtension.ofLoop (-1) * (r * s) = r * (DiagonalExtension.ofLoop (-1) * s) := by
    rw [← mul_assoc, ← Subgroup.mem_center_iff.mp DiagonalExtension.ofLoop_neg_one_mem_center,
      mul_assoc]
  simp only [oddSingle_apply, Pi.single_apply, hc, inv_mul_eq_iff_eq_mul]

/-- The convolution of Conway's vector `X_r` with a function `g` of `98280_x` is
`t ↦ 2 g(r⁻¹ t)`. -/
private theorem sum_shortVector_mul_apply_inv_mul (r : shortElements θ)
    {g : DiagonalExtension θ → ℚ} (hg : g ∈ shortModule ℚ θ) (t : DiagonalExtension θ) :
    ∑ u, (shortVector ℚ θ r : DiagonalExtension θ → ℚ) u * g (u⁻¹ * t) =
      2 * g ((r : DiagonalExtension θ)⁻¹ * t) := by
  have hz : (DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ))⁻¹ * t =
      DiagonalExtension.ofLoop (-1) * ((r : DiagonalExtension θ)⁻¹ * t) := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left DiagonalExtension.ofLoop_neg_one_mul_self,
      Subgroup.mem_center_iff.mp DiagonalExtension.ofLoop_neg_one_mem_center, mul_assoc]
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) fun u ↦ g (u⁻¹ * t)
  simp only [smul_eq_mul, one_mul, hz, apply_map_of_mem_oddSupported hg] at hsum
  rw [coe_shortVector, hsum]
  ring

omit [Fintype (DiagonalExtension θ)] in
/-- The function with value `1` at an element `x` that is not short and `-1` at `x_{-1} x`
vanishes on the short elements. -/
private theorem indicator_oddSingle_of_notMem {x : DiagonalExtension θ}
    (hx : x ∉ shortElements θ) :
    (shortElements θ).indicator (oddSingle (DiagonalExtension.ofLoop (-1) * ·) x (1 : ℚ)) = 0 := by
  funext t
  by_cases ht : t ∈ shortElements θ
  · have h1 : t ≠ x := fun h ↦ hx (h ▸ ht)
    have h2 : t ≠ DiagonalExtension.ofLoop (-1) * x := fun h ↦
      hx (ofLoop_neg_one_mul_mem_shortElements_iff.mp (h ▸ ht))
    rw [Set.indicator_of_mem ht, oddSingle_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
      sub_zero, Pi.zero_apply]
  · rw [Set.indicator_of_notMem ht, Pi.zero_apply]

/-- The component in `98280_x` of the product of Conway's vectors `X_r` and `X_s` is the
restriction to the short elements of the function with value `1` at `r s` and `-1` at
`x_{-1} r s`: it is `X_{r s}` when `r s` is short and zero otherwise. -/
theorem snd_griessEvenMul_shortVector_shortVector_apply (r s : shortElements θ)
    (t : DiagonalExtension θ) :
    ((griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s)).2 :
        DiagonalExtension θ → ℚ) t =
      (shortElements θ).indicator
        (oddSingle (DiagonalExtension.ofLoop (-1) * ·) ((r : DiagonalExtension θ) * s) (1 : ℚ))
        t := by
  rw [snd_griessEvenMul_apply]
  by_cases ht : t ∈ shortElements θ
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
      sum_shortVector_mul_apply_inv_mul r (shortVector ℚ θ s).property, coe_shortVector s,
      oddSingle_apply_inv_mul]
    simp
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    simp

/-- **The square of Conway's vector `X_r` in the Griess algebra is the operator
`λ_r ⊗ λ_r`.** -/
@[simp]
theorem griessEvenMul_shortVector_self (r : shortElements θ) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ r) = (shortOperator θ r, 0) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul_shortVector_shortVector, shortVector_apply_self, one_smul]
  · have h1 : (r : DiagonalExtension θ) * r ∉ shortElements θ := by
      rw [mul_self_of_mem_shortElements r.property]
      exact one_notMem_shortElements θ
    rw [snd_griessEvenMul_shortVector_shortVector_apply, indicator_oddSingle_of_notMem h1,
      ZeroMemClass.coe_zero]

/-- **The product of Conway's vectors `X_r` and `X_s` is `X_{r s}` when `r s` is short.** -/
theorem griessEvenMul_shortVector_shortVector (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s) =
      (0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · have h1 : (r : DiagonalExtension θ) ≠ s := fun h ↦ one_notMem_shortElements θ <| by
      rwa [h, mul_self_of_mem_shortElements s.property] at hrs
    have h2 : (r : DiagonalExtension θ) ≠
        DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ) := fun h ↦
      one_notMem_shortElements θ <| by
        rwa [h, mul_assoc, mul_self_of_mem_shortElements s.property,
          ofLoop_neg_one_mul_mem_shortElements_iff] at hrs
    rw [coe_fst_griessEvenMul_shortVector_shortVector, coe_shortVector, oddSingle_apply,
      Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero, zero_smul, ZeroMemClass.coe_zero]
  · rw [snd_griessEvenMul_shortVector_shortVector_apply, coe_shortVector]
    by_cases ht : t ∈ shortElements θ
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,
        apply_eq_zero_of_mem_oddSupported (oddSingle_mem_shortModule hrs 1) ht]

/-- **The product of Conway's vectors `X_r` and `X_s` is zero when `r s` is not short** and `r`
is neither `s` nor `x_{-1} s`. -/
theorem griessEvenMul_shortVector_shortVector_of_notMem (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∉ shortElements θ) (h1 : (r : DiagonalExtension θ) ≠ s)
    (h2 : (r : DiagonalExtension θ) ≠ DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ)) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s) = 0 := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul_shortVector_shortVector, coe_shortVector, oddSingle_apply,
      Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero, zero_smul, Prod.fst_zero,
      ZeroMemClass.coe_zero]
  · rw [snd_griessEvenMul_shortVector_shortVector_apply, indicator_oddSingle_of_notMem hrs,
      Prod.snd_zero, ZeroMemClass.coe_zero]

/-- Conway's vector `X_r` has norm `1`. -/
@[simp]
theorem griessEvenForm_shortVector_self (r : shortElements θ) :
    griessEvenForm θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ r) = 1 := by
  have hs := apply_map_of_mem_oddSupported (shortVector ℚ θ r).property (r : DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) (shortVector ℚ θ r : DiagonalExtension θ → ℚ)
  simp only [hs, shortVector_apply_self, smul_eq_mul, one_mul] at hsum
  rw [← coe_shortVector] at hsum
  rw [griessEvenForm_apply]
  dsimp only
  rw [hsum]
  simp
  norm_num

/-! ### The axes -/

variable (θ) in
/-- **The axis of a short element `r` of Conway's group `Q_x`**: the vector
`1 / 2 (λ_r ⊗ λ_r) - 2 X_r` of the Griess algebra. It is the axis of the `2A` involution `x_r`
of the Monster. -/
def griessAxis (r : shortElements θ) : GriessEven θ :=
  ((1 / 2 : ℚ) • shortOperator θ r, (-2 : ℚ) • shortVector ℚ θ r)

omit [Fintype (DiagonalExtension θ)] in
/-- The axis of a short element is `1 / 2 (λ_r ⊗ λ_r) - 2 X_r`. -/
theorem griessAxis_eq (r : shortElements θ) :
    griessAxis θ r = (1 / 2 : ℚ) • ((shortOperator θ r, 0) : GriessEven θ) +
      (-2 : ℚ) • ((0, shortVector ℚ θ r) : GriessEven θ) := by
  simp [griessAxis]

/-- **The square of an axis `v` of the Griess algebra is `16 v`**, so that `v / 16` is an
idempotent. -/
@[simp]
theorem griessEvenMul_griessAxis_self (r : shortElements θ) :
    griessEvenMul θ (griessAxis θ r) (griessAxis θ r) = (16 : ℚ) • griessAxis θ r := by
  have h1 := griessEvenMul_shortOperator_self (r : DiagonalExtension θ)
  have h2 : griessEvenMul θ (shortOperator θ r, 0) (0, shortVector ℚ θ r) =
      (0, (16 : ℚ) • shortVector ℚ θ r) := by
    rw [griessEvenMul_operator_shortVector, trace_shortOperator_mul_self r.property]
  rw [griessAxis_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2,
    griessEvenMul_shortVector_self, griessEvenMul_comm (0, shortVector ℚ θ r)]
  refine Prod.ext ?_ ?_ <;> simp [smul_smul] <;> module

/-- **An axis of the Griess algebra has norm `8`.** -/
@[simp]
theorem griessEvenForm_griessAxis_self (r : shortElements θ) :
    griessEvenForm θ (griessAxis θ r) (griessAxis θ r) = 8 := by
  have h1 : griessEvenForm θ (shortOperator θ r, 0) (shortOperator θ r, 0) = 16 := by
    rw [griessEvenForm_apply, trace_shortOperator_mul_self r.property]
    simp
  have h2 : griessEvenForm θ (shortOperator θ r, 0) (0, shortVector ℚ θ r) = 0 := by
    rw [griessEvenForm_apply]
    simp
  rw [griessAxis_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2,
    griessEvenForm_shortVector_self, (isSymm_griessEvenForm θ).eq (0, shortVector ℚ θ r)]
  norm_num

end TauCeti.BinaryGolay
