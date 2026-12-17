/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements.Operator
import TauCeti.Algebra.MonoidAlgebra.Basic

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

The form `TauCeti.BinaryGolay.griessEvenForm` is `(A, B) = tr(A B)` on `300_x`, and the form of
Conway's vector `X_r` with a vector `(A, f)` is `f(r)`
(`TauCeti.BinaryGolay.griessEvenForm_shortVector`): the vectors `X_r` have norm `1`, the vector
`X_r` is orthogonal to `X_s` unless `s` is `r` or `x_{-1} r`, and the two summands are
orthogonal. The form is invariant: `(a * b, c) = (a, b * c)`
(`TauCeti.BinaryGolay.griessEvenForm_griessEvenMul`). The identity of the algebra is the identity
endomorphism divided by `4`, of norm `3 / 2`.

The *axis* of a short element `r` is the vector `v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r`
(`TauCeti.BinaryGolay.griessAxis`), which the Monster attaches to its involution `x_r`. It
satisfies `v * v = 16 v` and `(v, v) = 8`
(`TauCeti.BinaryGolay.griessEvenMul_griessAxis_self`,
`TauCeti.BinaryGolay.griessEvenForm_griessAxis_self`): the vector `v / 16` is an idempotent of
the Griess algebra. Distinct short elements have distinct axes
(`TauCeti.BinaryGolay.griessAxis_injective`).

The elements of `98280_x` are functions on the finite group `Q_x`. The product of two functions
`f` and `g` has the component `1 / 2 ∑ f(s) g(s) (λ_s ⊗ λ_s)` in `300_x`, and its component in
`98280_x` is half the convolution `t ↦ ∑ f(r) g(r⁻¹ t)` restricted to the short elements; the
form of `f` and `g` is `1 / 2 ∑ f(s) g(s)`. The convolution is the product of the group algebra
of `Q_x`, and the product is defined through it, so that the definitions depend on no
enumeration of `Q_x`. The formulas with sums over `Q_x`
(`TauCeti.BinaryGolay.coe_fst_griessEvenMul`, `TauCeti.BinaryGolay.snd_griessEvenMul_apply`,
`TauCeti.BinaryGolay.griessEvenForm_apply`) hold for every `Fintype` instance on `Q_x`.

## Main definitions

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
  `TauCeti.BinaryGolay.griessEvenMul_shortVector_shortVector_of_mul_mem_shortElements`: the
  products `A * B`, `A * X_r`, `X_r * X_r`, and `X_r * X_s = X_{r s}` when `r s` is short.
* `TauCeti.BinaryGolay.griessEvenForm_shortVector`: the form of `X_r` with `(A, f)` is `f(r)`.
* `TauCeti.BinaryGolay.griessEvenMul_griessAxis_self`,
  `TauCeti.BinaryGolay.griessEvenForm_griessAxis_self`: an axis `v` satisfies `v * v = 16 v` and
  `(v, v) = 8`.
* `TauCeti.BinaryGolay.griessAxis_injective`: distinct short elements have distinct axes.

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

variable (θ) in
/-- The pairs of an endomorphism of the rational space of the Leech lattice and a function on
`Q_x`. The even part of the Griess algebra consists of the pairs of a self-adjoint endomorphism
and a function of `98280_x`. -/
private abbrev GriessEvenAmbient : Type :=
  Module.End ℚ (Fin 24 → ℚ) × (DiagonalExtension θ → ℚ)

variable (θ) in
/-- The inclusion of the even part of the Griess algebra in the pairs of an endomorphism and a
function on `Q_x`. -/
private def griessEvenSubtype : GriessEven θ →ₗ[ℚ] GriessEvenAmbient θ :=
  leechLattice.form.selfAdjointSubmodule.subtype.prodMap (shortModule ℚ θ).subtype

private theorem griessEvenSubtype_apply (a : GriessEven θ) :
    griessEvenSubtype θ a =
      ((a.1 : Module.End ℚ (Fin 24 → ℚ)), (a.2 : DiagonalExtension θ → ℚ)) :=
  rfl

variable (θ) in
/-- The functions on `Q_x` as the elements of the group algebra of `Q_x`: a function `f`
corresponds to the element with the coefficient `f(r)` at `r`. The convolution of two functions
is the product of the corresponding elements. -/
private def coeffFunEquiv :
    MonoidAlgebra ℚ (DiagonalExtension θ) ≃ₗ[ℚ] (DiagonalExtension θ → ℚ) :=
  MonoidAlgebra.coeffLinearEquiv ℚ ≪≫ₗ Finsupp.linearEquivFunOnFinite ℚ ℚ (DiagonalExtension θ)

@[simp]
private theorem coeffFunEquiv_apply (x : MonoidAlgebra ℚ (DiagonalExtension θ))
    (t : DiagonalExtension θ) : coeffFunEquiv θ x t = x.coeff t :=
  rfl

@[simp]
private theorem coeff_coeffFunEquiv_symm (f : DiagonalExtension θ → ℚ) (t : DiagonalExtension θ) :
    ((coeffFunEquiv θ).symm f).coeff t = f t :=
  rfl

variable (θ) in
/-- The component in `300_x` of the product of the even part of the Griess algebra, as a bilinear
map on the pairs of an endomorphism and a function on `Q_x`: the pairs `(A, f)` and `(B, g)` have
the product `2 (A B + B A) + 1 / 2 ∑ f(s) g(s) (λ_s ⊗ λ_s)`. -/
private def mulOperator :
    GriessEvenAmbient θ →ₗ[ℚ] GriessEvenAmbient θ →ₗ[ℚ] Module.End ℚ (Fin 24 → ℚ) :=
  letI := Fintype.ofFinite (DiagonalExtension θ)
  (2 : ℚ) • (LinearMap.mul ℚ (Module.End ℚ (Fin 24 → ℚ)) +
      (LinearMap.mul ℚ (Module.End ℚ (Fin 24 → ℚ))).flip).compl₁₂
        (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
    (1 / 2 : ℚ) • ((LinearMap.mul ℚ (DiagonalExtension θ → ℚ)).compr₂
      (Fintype.linearCombination ℚ fun s ↦
        (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ)))).compl₁₂
          (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

private theorem mulOperator_apply [Fintype (DiagonalExtension θ)]
    (A B : Module.End ℚ (Fin 24 → ℚ)) (f g : DiagonalExtension θ → ℚ) :
    mulOperator θ (A, f) (B, g) = (2 : ℚ) • (A * B + B * A) +
      (1 / 2 : ℚ) • ∑ s, (f s * g s) • (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ)) := by
  obtain rfl : ‹Fintype (DiagonalExtension θ)› = Fintype.ofFinite _ := Subsingleton.elim _ _
  simp [mulOperator, Fintype.linearCombination_apply]

variable (θ) in
/-- The component in `98280_x` of the product of the even part of the Griess algebra, as a
bilinear map on the pairs of an endomorphism and a function on `Q_x`: the product of the pairs
`(A, f)` and `(B, g)` has the value `tr(A (λ_t ⊗ λ_t)) g(t) + tr(B (λ_t ⊗ λ_t)) f(t)` at `t`
plus, when `t` is short, half the coefficient at `t` of the product of `f` and `g` in the group
algebra of `Q_x`. -/
private def mulFunction :
    GriessEvenAmbient θ →ₗ[ℚ] GriessEvenAmbient θ →ₗ[ℚ] DiagonalExtension θ → ℚ :=
  -- The bilinear map carrying `(A, f)` and `(B, g)` to the function `t ↦ tr(A (λ_t ⊗ λ_t)) g(t)`.
  let mixed : GriessEvenAmbient θ →ₗ[ℚ] GriessEvenAmbient θ →ₗ[ℚ] DiagonalExtension θ → ℚ :=
    (LinearMap.mul ℚ (DiagonalExtension θ → ℚ) ∘ₗ LinearMap.pi fun t ↦
      LinearMap.trace ℚ (Fin 24 → ℚ) ∘ₗ
        LinearMap.mulRight ℚ (shortOperator θ t : Module.End ℚ (Fin 24 → ℚ))).compl₁₂
          (LinearMap.fst ℚ _ _) (LinearMap.snd ℚ _ _)
  mixed + mixed.flip +
    (1 / 2 : ℚ) • (((LinearMap.mul ℚ (MonoidAlgebra ℚ (DiagonalExtension θ))).compl₁₂
      (coeffFunEquiv θ).symm.toLinearMap (coeffFunEquiv θ).symm.toLinearMap).compr₂
        (LinearMap.mulLeft ℚ ((shortElements θ).indicator 1) ∘ₗ
          (coeffFunEquiv θ).toLinearMap)).compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

private theorem mulFunction_apply (A B : Module.End ℚ (Fin 24 → ℚ))
    (f g : DiagonalExtension θ → ℚ) (t : DiagonalExtension θ) :
    mulFunction θ (A, f) (B, g) t =
      LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ t) * g t +
        LinearMap.trace ℚ (Fin 24 → ℚ) (B * shortOperator θ t) * f t +
        1 / 2 * (shortElements θ).indicator
          (fun t ↦ ((coeffFunEquiv θ).symm f * (coeffFunEquiv θ).symm g).coeff t) t := by
  by_cases ht : t ∈ shortElements θ <;> simp [mulFunction, ht]

/-- The product in the group algebra of `Q_x` of two functions of `98280_x` has the same
coefficients at the short elements for both orders of the functions. -/
private theorem indicator_coeff_mul_comm {f g : DiagonalExtension θ → ℚ}
    (hf : f ∈ shortModule ℚ θ) (hg : g ∈ shortModule ℚ θ) :
    (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm f * (coeffFunEquiv θ).symm g).coeff t) =
      (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm g * (coeffFunEquiv θ).symm f).coeff t) := by
  refine Set.indicator_congr fun t ht ↦ ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
  refine Finsupp.sum_congr fun r hr ↦ ?_
  have hr' : r ∈ shortElements θ := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hr (apply_eq_zero_of_mem_oddSupported hf h)
  simp only [coeff_coeffFunEquiv_symm]
  rw [mul_comm, apply_mul_comm_of_mem_shortModule_of_mem_shortElements hg
    (inv_mem_shortElements_iff.mpr hr') ht]

/-- The coefficients at the short elements of the product in the group algebra of `Q_x` of an
element with a function of `98280_x` change sign under multiplication of the short element by
the central element `x_{-1}`. -/
private theorem indicator_coeff_mul_ofLoop_neg_one_mul
    (x : MonoidAlgebra ℚ (DiagonalExtension θ)) {g : DiagonalExtension θ → ℚ}
    (hg : g ∈ shortModule ℚ θ) (t : DiagonalExtension θ) :
    (shortElements θ).indicator (fun t ↦ (x * (coeffFunEquiv θ).symm g).coeff t)
        (DiagonalExtension.ofLoop (-1) * t) =
      -(shortElements θ).indicator (fun t ↦ (x * (coeffFunEquiv θ).symm g).coeff t) t := by
  by_cases ht : t ∈ shortElements θ
  · rw [Set.indicator_of_mem (ofLoop_neg_one_mul_mem_shortElements_iff.mpr ht),
      Set.indicator_of_mem ht, MonoidAlgebra.coeff_mul_apply_left,
      MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : r⁻¹ * (DiagonalExtension.ofLoop (-1) * t) =
        DiagonalExtension.ofLoop (-1) * (r⁻¹ * t) := by
      rw [← mul_assoc, Subgroup.mem_center_iff.mp DiagonalExtension.ofLoop_neg_one_mem_center,
        mul_assoc]
    simp only [hc, coeff_coeffFunEquiv_symm, apply_map_of_mem_oddSupported hg, mul_neg]
  · rw [Set.indicator_of_notMem (ofLoop_neg_one_mul_mem_shortElements_iff.not.mpr ht),
      Set.indicator_of_notMem ht, neg_zero]

/-- The convolution term of the form of a product: for functions `f`, `h` of `98280_x` the sum
of `(f * g)(t) h(t)` equals the sum of `f(t) (g * h)(t)`, for the products in the group algebra
of `Q_x` restricted to the short elements. Both sums are the coefficient at the identity of the
product of the three functions. -/
private theorem sum_indicator_coeff_mul_mul [Fintype (DiagonalExtension θ)]
    {f h : DiagonalExtension θ → ℚ} (hf : f ∈ shortModule ℚ θ) (hh : h ∈ shortModule ℚ θ)
    (g : DiagonalExtension θ → ℚ) :
    ∑ t, (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm f * (coeffFunEquiv θ).symm g).coeff t) t * h t =
      ∑ t, f t * (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm g * (coeffFunEquiv θ).symm h).coeff t) t := by
  have h1 : ((coeffFunEquiv θ).symm f * (coeffFunEquiv θ).symm g *
      (coeffFunEquiv θ).symm h).coeff 1 = ∑ t, (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm f * (coeffFunEquiv θ).symm g).coeff t) t * h t := by
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ ↦ mul_zero _]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coeff_coeffFunEquiv_symm, one_mul]
    by_cases ht : t ∈ shortElements θ
    · rw [inv_eq_self_of_mem_shortElements ht, Set.indicator_of_mem ht]
    · rw [apply_eq_zero_of_mem_oddSupported hh ht, mul_zero, mul_zero]
  have h2 : ((coeffFunEquiv θ).symm f * ((coeffFunEquiv θ).symm g *
      (coeffFunEquiv θ).symm h)).coeff 1 = ∑ t, f t * (shortElements θ).indicator
        (fun t ↦ ((coeffFunEquiv θ).symm g * (coeffFunEquiv θ).symm h).coeff t) t := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coeff_coeffFunEquiv_symm, mul_one]
    by_cases ht : t ∈ shortElements θ
    · rw [inv_eq_self_of_mem_shortElements ht, Set.indicator_of_mem ht]
    · rw [apply_eq_zero_of_mem_oddSupported hf ht, zero_mul, zero_mul]
  rw [← h1, ← h2, mul_assoc]

/-- The product in the group algebra of `Q_x` of the functions with value `1` at `r` and `-1` at
`x_{-1} r`, and with value `1` at `s` and `-1` at `x_{-1} s`, is twice the function with value
`1` at `r s` and `-1` at `x_{-1} r s`. -/
private theorem coeffFunEquiv_symm_oddSingle_mul [DecidableEq (DiagonalExtension θ)]
    (r s : DiagonalExtension θ) :
    (coeffFunEquiv θ).symm (oddSingle (DiagonalExtension.ofLoop (-1) * ·) r (1 : ℚ)) *
        (coeffFunEquiv θ).symm (oddSingle (DiagonalExtension.ofLoop (-1) * ·) s (1 : ℚ)) =
      (2 : ℚ) • (coeffFunEquiv θ).symm
        (oddSingle (DiagonalExtension.ofLoop (-1) * ·) (r * s) (1 : ℚ)) := by
  have key (x : DiagonalExtension θ) :
      (coeffFunEquiv θ).symm (oddSingle (DiagonalExtension.ofLoop (-1) * ·) x (1 : ℚ)) =
        MonoidAlgebra.single x 1 - MonoidAlgebra.single (DiagonalExtension.ofLoop (-1) * x) 1 := by
    ext u
    simp [oddSingle_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  have h1 : r * (DiagonalExtension.ofLoop (-1) * s) = DiagonalExtension.ofLoop (-1) * (r * s) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp DiagonalExtension.ofLoop_neg_one_mem_center,
      mul_assoc]
  have h2 (x : DiagonalExtension θ) :
      DiagonalExtension.ofLoop (-1) * (DiagonalExtension.ofLoop (-1) * x) = x := by
    rw [← mul_assoc, DiagonalExtension.ofLoop_neg_one_mul_self, one_mul]
  simp only [key, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_assoc, h1, h2]
  module

private theorem mulOperator_mem (a b : GriessEven θ) :
    mulOperator θ (griessEvenSubtype θ a) (griessEvenSubtype θ b) ∈
      leechLattice.form.selfAdjointSubmodule := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  have ha := (LinearMap.mem_selfAdjointSubmodule _).mp a.1.property
  have hb := (LinearMap.mem_selfAdjointSubmodule _).mp b.1.property
  rw [griessEvenSubtype_apply, griessEvenSubtype_apply, mulOperator_apply]
  refine add_mem (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ (sum_mem fun s _ ↦ Submodule.smul_mem _ _ (shortOperator θ s).property))
  have h := (ha.mul hb).add (hb.mul ha)
  rw [add_comm (⇑((b.1 : Module.End ℚ (Fin 24 → ℚ)) * a.1)), ← LinearMap.coe_add] at h
  exact (LinearMap.mem_selfAdjointSubmodule _).mpr h

private theorem mulFunction_mem (a b : GriessEven θ) :
    mulFunction θ (griessEvenSubtype θ a) (griessEvenSubtype θ b) ∈ shortModule ℚ θ := by
  refine mem_oddSupported_iff.mpr ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [griessEvenSubtype_apply, griessEvenSubtype_apply, mulFunction_apply, mulFunction_apply,
      indicator_coeff_mul_ofLoop_neg_one_mul _ b.2.property, shortOperator_ofLoop_neg_one_mul,
      apply_map_of_mem_oddSupported a.2.property, apply_map_of_mem_oddSupported b.2.property]
    ring
  · rw [griessEvenSubtype_apply, griessEvenSubtype_apply, mulFunction_apply,
      Set.indicator_of_notMem ht,
      apply_eq_zero_of_mem_oddSupported a.2.property ht,
      apply_eq_zero_of_mem_oddSupported b.2.property ht]
    ring

variable (θ) in
/-- The product of the even part of the Griess algebra, as a bilinear map on the pairs of an
endomorphism and a function on `Q_x`. -/
private def mulAmbient :
    GriessEvenAmbient θ →ₗ[ℚ] GriessEvenAmbient θ →ₗ[ℚ] GriessEvenAmbient θ :=
  (mulOperator θ).compr₂ (LinearMap.inl ℚ _ _) + (mulFunction θ).compr₂ (LinearMap.inr ℚ _ _)

private theorem mulAmbient_apply (a b : GriessEvenAmbient θ) :
    mulAmbient θ a b = (mulOperator θ a b, mulFunction θ a b) := by
  simp [mulAmbient]

private theorem griessEvenSubtype_injective : Function.Injective (griessEvenSubtype θ) :=
  fun _ _ h ↦ Prod.ext (Subtype.ext (congr_arg Prod.fst h)) (Subtype.ext (congr_arg Prod.snd h))

private theorem mulAmbient_mem_range (a b : GriessEven θ) :
    (mulAmbient θ).compl₁₂ (griessEvenSubtype θ) (griessEvenSubtype θ) a b ∈
      LinearMap.range (griessEvenSubtype θ) := by
  rw [LinearMap.compl₁₂_apply, mulAmbient_apply]
  exact ⟨(⟨_, mulOperator_mem a b⟩, ⟨_, mulFunction_mem a b⟩), rfl⟩

variable (θ) in
/-- **The product of the even part `300_x ⊕ 98280_x` of the Griess algebra**, as a bilinear map.
For self-adjoint endomorphisms `A`, `B` and Conway's vectors `X_r`, `X_s` of short elements it
is given by `A * B = 2 (A B + B A)`, `A * X_r = tr(A (λ_r ⊗ λ_r)) X_r`,
`X_r * X_r = λ_r ⊗ λ_r` and `X_r * X_s = X_{r s}` when `r s` is short, while `X_r * X_s = 0` when
`r s` is not short and `s` is neither `r` nor `x_{-1} r`. -/
def griessEvenMul : GriessEven θ →ₗ[ℚ] GriessEven θ →ₗ[ℚ] GriessEven θ :=
  LinearMap.codRestrict₂ ((mulAmbient θ).compl₁₂ (griessEvenSubtype θ) (griessEvenSubtype θ))
    (griessEvenSubtype θ) griessEvenSubtype_injective mulAmbient_mem_range

private theorem griessEvenSubtype_griessEvenMul (a b : GriessEven θ) :
    (((griessEvenMul θ a b).1 : Module.End ℚ (Fin 24 → ℚ)),
        ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ)) =
      (mulOperator θ (a.1, a.2) (b.1, b.2), mulFunction θ (a.1, a.2) (b.1, b.2)) := by
  rw [← griessEvenSubtype_apply, ← griessEvenSubtype_apply a, ← griessEvenSubtype_apply b,
    griessEvenMul, LinearMap.codRestrict₂_apply, LinearMap.compl₁₂_apply, mulAmbient_apply]

/-- The component in `300_x` of a product in the even part of the Griess algebra: for
`a = (A, f)` and `b = (B, g)` it is `2 (A B + B A) + 1 / 2 ∑ f(s) g(s) (λ_s ⊗ λ_s)`, the sum over
the elements `s` of `Q_x`. -/
theorem coe_fst_griessEvenMul [Fintype (DiagonalExtension θ)] (a b : GriessEven θ) :
    ((griessEvenMul θ a b).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (2 : ℚ) • ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1 + b.1 * a.1) +
        (1 / 2 : ℚ) • ∑ s, ((a.2 : DiagonalExtension θ → ℚ) s *
          (b.2 : DiagonalExtension θ → ℚ) s) • (shortOperator θ s : Module.End ℚ (Fin 24 → ℚ)) :=
  (Prod.mk.inj (griessEvenSubtype_griessEvenMul a b)).1.trans (mulOperator_apply _ _ _ _)

/-- The component in `98280_x` of a product in the even part of the Griess algebra, with the
convolution written as a product in the group algebra of `Q_x`. -/
private theorem snd_griessEvenMul_apply_coeff (a b : GriessEven θ) (t : DiagonalExtension θ) :
    ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ) t =
      LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          (b.2 : DiagonalExtension θ → ℚ) t +
        LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) *
          (a.2 : DiagonalExtension θ → ℚ) t +
        1 / 2 * (shortElements θ).indicator (fun t ↦ ((coeffFunEquiv θ).symm a.2 *
          (coeffFunEquiv θ).symm b.2).coeff t) t :=
  (congr_fun (Prod.mk.inj (griessEvenSubtype_griessEvenMul a b)).2 t).trans
    (mulFunction_apply _ _ _ _ t)

/-- The component in `98280_x` of a product in the even part of the Griess algebra: for
`a = (A, f)` and `b = (B, g)` its value at `t` is
`tr(A (λ_t ⊗ λ_t)) g(t) + tr(B (λ_t ⊗ λ_t)) f(t)` plus, when `t` is short, half the convolution
`∑ f(r) g(r⁻¹ t)` over the elements `r` of `Q_x`. -/
theorem snd_griessEvenMul_apply [Fintype (DiagonalExtension θ)] (a b : GriessEven θ)
    (t : DiagonalExtension θ) :
    ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ) t =
      LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          (b.2 : DiagonalExtension θ → ℚ) t +
        LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) *
          (a.2 : DiagonalExtension θ → ℚ) t +
        1 / 2 * (shortElements θ).indicator (fun t ↦ ∑ r, (a.2 : DiagonalExtension θ → ℚ) r *
          (b.2 : DiagonalExtension θ → ℚ) (r⁻¹ * t)) t := by
  simp only [snd_griessEvenMul_apply_coeff, MonoidAlgebra.coeff_mul_eq_sum,
    coeff_coeffFunEquiv_symm]

/-- **The product of the even part of the Griess algebra is commutative.** -/
theorem griessEvenMul_comm (a b : GriessEven θ) : griessEvenMul θ a b = griessEvenMul θ b a := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · simp only [coe_fst_griessEvenMul, add_comm, mul_comm]
  · rw [snd_griessEvenMul_apply_coeff, snd_griessEvenMul_apply_coeff,
      indicator_coeff_mul_comm a.2.property b.2.property,
      add_comm (LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) * _)]

/-! ### The invariant form -/

variable (θ) in
/-- **The invariant form of the even part of the Griess algebra**: for `a = (A, f)` and
`b = (B, g)` it is `tr(A B) + 1 / 2 ∑ f(s) g(s)`, the sum over the elements `s` of `Q_x`.
Conway's vectors `X_r` have norm `1` and the operators `λ_r ⊗ λ_r` have norm `16`. -/
def griessEvenForm : LinearMap.BilinForm ℚ (GriessEven θ) :=
  letI := Fintype.ofFinite (DiagonalExtension θ)
  (((LinearMap.mul ℚ (Module.End ℚ (Fin 24 → ℚ))).compr₂
        (LinearMap.trace ℚ (Fin 24 → ℚ))).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
      (1 / 2 : ℚ) • (dotProductBilin ℚ ℚ).compl₁₂ (LinearMap.snd ℚ _ _)
        (LinearMap.snd ℚ _ _)).compl₁₂ (griessEvenSubtype θ) (griessEvenSubtype θ)

/-- The invariant form of the even part of the Griess algebra: for `a = (A, f)` and
`b = (B, g)` it is `tr(A B) + 1 / 2 ∑ f(s) g(s)`. -/
theorem griessEvenForm_apply [Fintype (DiagonalExtension θ)] (a b : GriessEven θ) :
    griessEvenForm θ a b =
      LinearMap.trace ℚ (Fin 24 → ℚ) ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1) +
        1 / 2 * ∑ s, (a.2 : DiagonalExtension θ → ℚ) s * (b.2 : DiagonalExtension θ → ℚ) s := by
  obtain rfl : ‹Fintype (DiagonalExtension θ)› = Fintype.ofFinite _ := Subsingleton.elim _ _
  simp [griessEvenForm, griessEvenSubtype_apply, dotProduct]

variable (θ) in
/-- The invariant form of the even part of the Griess algebra is symmetric. -/
theorem isSymm_griessEvenForm : (griessEvenForm θ).IsSymm :=
  ⟨fun a b ↦ by
    have := Fintype.ofFinite (DiagonalExtension θ)
    rw [griessEvenForm_apply, griessEvenForm_apply, LinearMap.trace_mul_comm]
    simp only [mul_comm]⟩

/-- The trace of the product of an endomorphism `C` with the component in `300_x` of a product
in the even part of the Griess algebra. -/
private theorem trace_mul_coe_fst_griessEvenMul [Fintype (DiagonalExtension θ)]
    (C : Module.End ℚ (Fin 24 → ℚ)) (a b : GriessEven θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (C * (griessEvenMul θ a b).1) =
      2 * LinearMap.trace ℚ (Fin 24 → ℚ) (C * (a.1 * b.1 + b.1 * a.1)) +
        1 / 2 * ∑ s, LinearMap.trace ℚ (Fin 24 → ℚ) (C * shortOperator θ s) *
          ((a.2 : DiagonalExtension θ → ℚ) s * (b.2 : DiagonalExtension θ → ℚ) s) := by
  rw [coe_fst_griessEvenMul]
  simp only [mul_add, mul_smul_comm, Finset.mul_sum, map_add, map_smul, map_sum, smul_eq_mul,
    mul_comm (LinearMap.trace ℚ (Fin 24 → ℚ) _)]

/-- The sum of the products of the values of the component in `98280_x` of a product in the
even part of the Griess algebra with the values of a function `h`. -/
private theorem sum_snd_griessEvenMul_mul [Fintype (DiagonalExtension θ)] (a b : GriessEven θ)
    (h : DiagonalExtension θ → ℚ) :
    ∑ t, ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ) t * h t =
      ∑ t, LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          ((b.2 : DiagonalExtension θ → ℚ) t * h t) +
        ∑ t, LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) *
          ((a.2 : DiagonalExtension θ → ℚ) t * h t) +
        1 / 2 * ∑ t, (shortElements θ).indicator (fun t ↦ ((coeffFunEquiv θ).symm a.2 *
          (coeffFunEquiv θ).symm b.2).coeff t) t * h t := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [snd_griessEvenMul_apply_coeff]
  ring

/-- The sum of the products of the values of a function `h` with the values of the component in
`98280_x` of a product in the even part of the Griess algebra. -/
private theorem sum_mul_snd_griessEvenMul [Fintype (DiagonalExtension θ)]
    (h : DiagonalExtension θ → ℚ) (a b : GriessEven θ) :
    ∑ t, h t * ((griessEvenMul θ a b).2 : DiagonalExtension θ → ℚ) t =
      ∑ t, LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          (h t * (b.2 : DiagonalExtension θ → ℚ) t) +
        ∑ t, LinearMap.trace ℚ (Fin 24 → ℚ) (b.1 * shortOperator θ t) *
          (h t * (a.2 : DiagonalExtension θ → ℚ) t) +
        1 / 2 * ∑ t, h t * (shortElements θ).indicator (fun t ↦ ((coeffFunEquiv θ).symm a.2 *
          (coeffFunEquiv θ).symm b.2).coeff t) t := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [snd_griessEvenMul_apply_coeff]
  ring

/-- **The form of the even part of the Griess algebra is invariant**: `(a * b, c) = (a, b * c)`,
so that the multiplication by a vector is a self-adjoint operator. -/
theorem griessEvenForm_griessEvenMul (a b c : GriessEven θ) :
    griessEvenForm θ (griessEvenMul θ a b) c = griessEvenForm θ a (griessEvenMul θ b c) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  -- The products of the operators: the trace is invariant under cyclic permutations.
  have hop : LinearMap.trace ℚ (Fin 24 → ℚ) (c.1 * ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * b.1 +
        b.1 * a.1)) =
      LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * ((b.1 : Module.End ℚ (Fin 24 → ℚ)) * c.1 +
        c.1 * b.1)) := by
    rw [mul_add, mul_add, map_add, map_add,
      LinearMap.trace_mul_cycle' ℚ (a.1 : Module.End ℚ (Fin 24 → ℚ)) b.1 c.1,
      LinearMap.trace_mul_cycle' ℚ (c.1 : Module.End ℚ (Fin 24 → ℚ)) b.1 a.1]
  -- The convolutions: both sums are a coefficient of the product of the three functions.
  have hconv := sum_indicator_coeff_mul_mul a.2.property c.2.property b.2
  -- The remaining terms pair an operator with the product of two functions, and agree.
  rw [griessEvenForm_apply, griessEvenForm_apply, LinearMap.trace_mul_comm,
    trace_mul_coe_fst_griessEvenMul, trace_mul_coe_fst_griessEvenMul, sum_snd_griessEvenMul_mul,
    sum_mul_snd_griessEvenMul]
  linear_combination 2 * hop + (1 / 4 : ℚ) * hconv

/-! ### The identity -/

/-- **The vector `TauCeti.BinaryGolay.griessEvenOne` is an identity** for the product of the even
part of the Griess algebra. -/
@[simp]
theorem griessEvenMul_griessEvenOne_left (a : GriessEven θ) :
    griessEvenMul θ (griessEvenOne θ) a = a := by
  have := Fintype.ofFinite (DiagonalExtension θ)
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
  have := Fintype.ofFinite (DiagonalExtension θ)
  rw [griessEvenForm_apply]
  simp [coe_fst_griessEvenOne, snd_griessEvenOne, LinearMap.trace_one]
  norm_num

/-! ### Products of the operators and of Conway's vectors -/

/-- The product of two self-adjoint endomorphisms `A` and `B` in the Griess algebra has the
component `2 (A B + B A)` in `300_x`. -/
theorem coe_fst_griessEvenMul_operator_operator (A B : leechLattice.form.selfAdjointSubmodule) :
    ((griessEvenMul θ (A, 0) (B, 0)).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (2 : ℚ) • ((A : Module.End ℚ (Fin 24 → ℚ)) * B + B * A) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  rw [coe_fst_griessEvenMul]
  simp

/-- The product of two self-adjoint endomorphisms in the Griess algebra has no component in
`98280_x`. -/
theorem snd_griessEvenMul_operator_operator (A B : leechLattice.form.selfAdjointSubmodule) :
    (griessEvenMul θ (A, 0) (B, 0)).2 = 0 := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  refine Subtype.ext (funext fun t ↦ ?_)
  rw [snd_griessEvenMul_apply]
  simp

/-- The square of the operator `λ_r ⊗ λ_r` in the Griess algebra is `16 (λ_r ⊗ λ_r)`. -/
@[simp]
theorem griessEvenMul_shortOperator_self (x : DiagonalExtension θ) :
    griessEvenMul θ (shortOperator θ x, 0) (shortOperator θ x, 0) =
      ((16 : ℚ) • shortOperator θ x, 0) := by
  refine Prod.ext (Subtype.ext ?_) (snd_griessEvenMul_operator_operator _ _)
  rw [coe_fst_griessEvenMul_operator_operator, shortOperator_mul_self, ← two_smul ℚ, smul_smul,
    smul_smul, Submodule.coe_smul]
  norm_num

/-- The product of a self-adjoint endomorphism `A` with Conway's vector `X_r` is
`tr(A (λ_r ⊗ λ_r)) X_r`. -/
theorem griessEvenMul_operator_shortVector (A : leechLattice.form.selfAdjointSubmodule)
    (r : shortElements θ) :
    griessEvenMul θ (A, 0) (0, shortVector ℚ θ r) =
      (0, LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ r) • shortVector ℚ θ r) := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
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
    · simp [coe_shortVector, oddSingle_apply_of_ne_of_ne h1 h2]

/-- The component in `300_x` of the product of Conway's vectors `X_r` and `X_s` is
`X_s(r) (λ_r ⊗ λ_r)`: it is `λ_r ⊗ λ_r` for `s = r`, its negative for `s = x_{-1} r`, and zero
otherwise. -/
theorem coe_fst_griessEvenMul_shortVector_shortVector (r s : shortElements θ) :
    ((griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s)).1 :
        Module.End ℚ (Fin 24 → ℚ)) =
      (shortVector ℚ θ s : DiagonalExtension θ → ℚ) r •
        (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
  have hs := apply_map_of_mem_oddSupported (shortVector ℚ θ s).property (r : DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) fun u ↦ (shortVector ℚ θ s : DiagonalExtension θ → ℚ) u •
      (shortOperator θ u : Module.End ℚ (Fin 24 → ℚ))
  simp only [hs, shortOperator_ofLoop_neg_one_mul, one_smul] at hsum
  rw [coe_fst_griessEvenMul]
  simp only [ZeroMemClass.coe_zero, mul_zero, add_zero, smul_zero, zero_add, mul_smul,
    coe_shortVector r, hsum]
  module

/-- The component in `98280_x` of the product of Conway's vectors `X_r` and `X_s` is the
restriction to the short elements of the function with value `1` at `r s` and `-1` at
`x_{-1} r s`: it is `X_{r s}` when `r s` is short and zero otherwise. -/
theorem snd_griessEvenMul_shortVector_shortVector_apply [DecidableEq (DiagonalExtension θ)]
    (r s : shortElements θ) (t : DiagonalExtension θ) :
    ((griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s)).2 :
        DiagonalExtension θ → ℚ) t =
      (shortElements θ).indicator
        (oddSingle (DiagonalExtension.ofLoop (-1) * ·) ((r : DiagonalExtension θ) * s) (1 : ℚ))
        t := by
  rw [snd_griessEvenMul_apply_coeff, coe_shortVector r, coe_shortVector s]
  by_cases ht : t ∈ shortElements θ
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, coeffFunEquiv_symm_oddSingle_mul]
    simp
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    simp

/-- **The square of Conway's vector `X_r` in the Griess algebra is the operator
`λ_r ⊗ λ_r`.** -/
@[simp]
theorem griessEvenMul_shortVector_self (r : shortElements θ) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ r) = (shortOperator θ r, 0) := by
  classical
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul_shortVector_shortVector, shortVector_apply_self, one_smul]
  · have h1 : (r : DiagonalExtension θ) * r ∉ shortElements θ := by
      rw [mul_self_eq_one_of_mem_shortElements r.property]
      exact one_notMem_shortElements θ
    rw [snd_griessEvenMul_shortVector_shortVector_apply,
      indicator_oddSingle_eq_zero_of_notMem_of_notMem h1
        (ofLoop_neg_one_mul_mem_shortElements_iff.not.mpr h1),
      ZeroMemClass.coe_zero]

/-- **The product of Conway's vectors `X_r` and `X_s` is `X_{r s}` when `r s` is short.** -/
theorem griessEvenMul_shortVector_shortVector_of_mul_mem_shortElements (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s) =
      (0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) := by
  classical
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · have h1 : (r : DiagonalExtension θ) ≠ s := fun h ↦ one_notMem_shortElements θ <| by
      rwa [h, mul_self_eq_one_of_mem_shortElements s.property] at hrs
    have h2 : (r : DiagonalExtension θ) ≠
        DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ) := fun h ↦
      one_notMem_shortElements θ <| by
        rwa [h, mul_assoc, mul_self_eq_one_of_mem_shortElements s.property,
          ofLoop_neg_one_mul_mem_shortElements_iff] at hrs
    rw [coe_fst_griessEvenMul_shortVector_shortVector, coe_shortVector,
      oddSingle_apply_of_ne_of_ne h1 h2, zero_smul, ZeroMemClass.coe_zero]
  · rw [snd_griessEvenMul_shortVector_shortVector_apply, coe_shortVector]
    by_cases ht : t ∈ shortElements θ
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,
        apply_eq_zero_of_mem_oddSupported (oddSingle_mem_shortModule hrs 1) ht]

/-- **The product of Conway's vectors `X_r` and `X_s` is zero when `r s` is not short** and `r`
is neither `s` nor `x_{-1} s`. -/
theorem griessEvenMul_shortVector_shortVector_eq_zero_of_mul_notMem_of_ne_of_ne_ofLoop_neg_one_mul
    (r s : shortElements θ) (hrs : (r : DiagonalExtension θ) * s ∉ shortElements θ)
    (h1 : (r : DiagonalExtension θ) ≠ s)
    (h2 : (r : DiagonalExtension θ) ≠ DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ)) :
    griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s) = 0 := by
  classical
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [coe_fst_griessEvenMul_shortVector_shortVector, coe_shortVector,
      oddSingle_apply_of_ne_of_ne h1 h2, zero_smul, Prod.fst_zero, ZeroMemClass.coe_zero]
  · rw [snd_griessEvenMul_shortVector_shortVector_apply,
      indicator_oddSingle_eq_zero_of_notMem_of_notMem hrs
        (ofLoop_neg_one_mul_mem_shortElements_iff.not.mpr hrs),
      Prod.snd_zero, ZeroMemClass.coe_zero]

/-- **The form of Conway's vector `X_r` with a vector `(A, f)` of the even part of the Griess
algebra is `f(r)`.** So `X_r` is orthogonal to the summand `300_x` and to the vectors `X_s` with
`s` neither `r` nor `x_{-1} r`. -/
@[simp]
theorem griessEvenForm_shortVector (r : shortElements θ) (a : GriessEven θ) :
    griessEvenForm θ (0, shortVector ℚ θ r) a = (a.2 : DiagonalExtension θ → ℚ) r := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) (a.2 : DiagonalExtension θ → ℚ)
  simp only [apply_map_of_mem_oddSupported a.2.property, smul_eq_mul, one_mul] at hsum
  rw [griessEvenForm_apply, coe_shortVector, hsum]
  simp
  ring

/-- Conway's vector `X_r` has norm `1`. -/
theorem griessEvenForm_shortVector_self (r : shortElements θ) :
    griessEvenForm θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ r) = 1 := by
  rw [griessEvenForm_shortVector, shortVector_apply_self]

/-! ### The axes -/

variable (θ) in
/-- **The axis of a short element `r` of Conway's group `Q_x`**: the vector
`1 / 2 (λ_r ⊗ λ_r) - 2 X_r` of the Griess algebra. It is the axis of the `2A` involution `x_r`
of the Monster. -/
def griessAxis (r : shortElements θ) : GriessEven θ :=
  ((1 / 2 : ℚ) • shortOperator θ r, (-2 : ℚ) • shortVector ℚ θ r)

/-- The component in `300_x` of the axis of a short element `r` is `1 / 2 (λ_r ⊗ λ_r)`. -/
@[simp]
theorem fst_griessAxis (r : shortElements θ) :
    (griessAxis θ r).1 = (1 / 2 : ℚ) • shortOperator θ r :=
  (rfl)

/-- The component in `98280_x` of the axis of a short element `r` is `-2 X_r`. -/
@[simp]
theorem snd_griessAxis (r : shortElements θ) :
    (griessAxis θ r).2 = (-2 : ℚ) • shortVector ℚ θ r :=
  (rfl)

/-- The axis of a short element is `1 / 2 (λ_r ⊗ λ_r) - 2 X_r`. -/
theorem griessAxis_eq (r : shortElements θ) :
    griessAxis θ r = (1 / 2 : ℚ) • ((shortOperator θ r, 0) : GriessEven θ) +
      (-2 : ℚ) • ((0, shortVector ℚ θ r) : GriessEven θ) := by
  simp [Prod.ext_iff]

/-- **The axes of distinct short elements are distinct**: the component in `98280_x` of the axis
of `r` is `-2 X_r`, which determines `r`. -/
theorem griessAxis_injective : Function.Injective (griessAxis θ) := fun r s h ↦ by
  have h2 := congr_arg Prod.snd h
  rw [snd_griessAxis, snd_griessAxis] at h2
  exact shortVector_injective (smul_right_injective _ (by norm_num : (-2 : ℚ) ≠ 0) h2)

/-- The axes of the short elements `r` and `s` are equal exactly when `r = s`. -/
@[simp]
theorem griessAxis_inj {r s : shortElements θ} : griessAxis θ r = griessAxis θ s ↔ r = s :=
  griessAxis_injective.eq_iff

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
  have := Fintype.ofFinite (DiagonalExtension θ)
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
