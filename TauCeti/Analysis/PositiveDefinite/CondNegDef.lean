/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.LinearAlgebra.Matrix.CondNegSemidef
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Schoenberg
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Conditionally negative definite functions on an additive group

A real function `γ` on an additive commutative group is *conditionally negative definite* when
`∑ᵢ ∑ⱼ cᵢ cⱼ γ(xᵢ - xⱼ) ≤ 0` for all points `xᵢ` and real coefficients `cᵢ` with `∑ᵢ cᵢ = 0`.
Semivariograms `γ(h) = Var(Z(x + h) - Z(x)) / 2` of random fields with stationary increments
are even conditionally negative definite functions with `γ 0 = 0`. The predicate alone does not
require evenness or vanishing at zero. For an even function it states that the
translation-invariant kernel `(s, t) ↦ γ (s - t)` is conditionally negative semidefinite
(`Matrix.CondNegSemidef`), and by Schoenberg's theorem it holds if and only if every `exp (-t γ)`,
`t > 0`, is positive definite.

## Main definitions

* `TauCeti.IsCondNegDef`: conditionally negative definite real functions on an additive
  commutative group.

## Main statements

* `TauCeti.IsCondNegDef.sum_nonpos`: the defining inequality for every finite index type.
* `TauCeti.IsCondNegDef.dotProduct_mulVec_nonpos`: the same inequality in matrix form, for the
  matrix `(γ(xᵢ - xⱼ))`.
* `TauCeti.condNegSemidef_iff_isCondNegDef_and_even`: the kernel `(s, t) ↦ γ (s - t)` is
  conditionally negative semidefinite if and only if `γ` is conditionally negative definite and
  even.
* `TauCeti.isCondNegDef_iff_posSemidef_centered`: an even `γ` is conditionally negative definite
  if and only if the kernel `(s, t) ↦ γ s + γ t - γ (s - t) - γ 0` is positive semidefinite.
* `TauCeti.isCondNegDef_iff_forall_isPositiveDefiniteSub_exp`: an even `γ` is conditionally
  negative definite if and only if `exp (-t γ)` is positive definite for every `t > 0`.
* `TauCeti.isCondNegDef_norm_rpow`: on a real inner product space, `‖h‖ ^ α` is conditionally
  negative definite for `0 ≤ α ≤ 2`; the range `0 < α ≤ 2` gives the power variograms.
* `TauCeti.posSemidef_exp_neg_mul_norm_sub_rpow`: on a real inner product space, the powered
  exponential kernel `exp (-c ‖s - t‖ ^ α)` is positive semidefinite for `c ≥ 0`, `0 ≤ α ≤ 2`.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, Proposition 1.2, pp. 8–9, and pp. 10–11.
* J.-P. Chiles and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, pp. 69–70.

The definition and the statement for `‖h‖ ^ α` follow `IsCondNegDef` and `isCondNegDef_norm_rpow`
in B. Braams, `lean-MSSS`, file `MSSS/RandomFields/Variogram.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {G : Type*} [AddCommGroup G] {γ : G → ℝ}

/-- A real function `γ` on an additive commutative group is **conditionally negative definite**
when `∑ᵢ ∑ⱼ cᵢ cⱼ γ(xᵢ - xⱼ) ≤ 0` for every finite family of points `x : Fin n → G` and of real
coefficients `c : Fin n → ℝ` with `∑ᵢ cᵢ = 0`. -/
def IsCondNegDef (γ : G → ℝ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (x : Fin n → G), ∑ i, c i = 0 →
    ∑ i, ∑ j, c i * c j * γ (x i - x j) ≤ 0

/-- The defining finite-family characterization of a conditionally negative definite function. -/
theorem isCondNegDef_iff_forall_sum_nonpos :
    IsCondNegDef γ ↔ ∀ (n : ℕ) (c : Fin n → ℝ) (x : Fin n → G), ∑ i, c i = 0 →
      ∑ i, ∑ j, c i * c j * γ (x i - x j) ≤ 0 :=
  Iff.rfl

/-- The defining inequality of a conditionally negative definite function holds for families
indexed by an arbitrary finite type, not just `Fin n`. -/
theorem IsCondNegDef.sum_nonpos (hγ : IsCondNegDef γ) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (x : ι → G) (hc : ∑ i, c i = 0) : ∑ i, ∑ j, c i * c j * γ (x i - x j) ≤ 0 := by
  let e := (Fintype.equivFin ι).symm
  have h := hγ _ (c ∘ e) (x ∘ e) ((e.sum_comp c).trans hc)
  simp only [Function.comp_apply] at h
  rwa [e.sum_comp fun i ↦ ∑ j, c i * c (e j) * γ (x i - x (e j)),
    Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ c i * c j * γ (x i - x j)] at h

open Matrix in
/-- For a conditionally negative definite `γ` and points `x : ι → G`, the quadratic form of the
matrix `(γ(xᵢ - xⱼ))` is nonpositive on the vectors summing to `0`. -/
theorem IsCondNegDef.dotProduct_mulVec_nonpos (hγ : IsCondNegDef γ) {ι : Type*} [Fintype ι]
    (x : ι → G) {d : ι → ℝ} (hd : ∑ i, d i = 0) :
    d ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ d ≤ 0 := by
  refine le_of_eq_of_le ?_ (hγ.sum_nonpos d x hd)
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The translation-invariant kernel `(s, t) ↦ γ (s - t)` of an even conditionally negative
definite function is conditionally negative semidefinite. -/
theorem IsCondNegDef.condNegSemidef (hγ : IsCondNegDef γ) (heven : Function.Even γ) :
    (Matrix.of fun s t ↦ γ (s - t)).CondNegSemidef := by
  refine Matrix.condNegSemidef_iff_finite_sum.mpr ⟨fun s t ↦ ?_, fun {ι : Type} _ x c hc ↦ ?_⟩
  · simpa only [Matrix.of_apply, star_trivial, neg_sub] using (heven (s - t)).symm
  · simpa only [star_trivial, Matrix.of_apply, mul_right_comm _ (γ _)] using hγ.sum_nonpos c x hc

/-- A function whose translation-invariant kernel `(s, t) ↦ γ (s - t)` is conditionally negative
semidefinite is conditionally negative definite. -/
theorem IsCondNegDef.of_condNegSemidef (h : (Matrix.of fun s t ↦ γ (s - t)).CondNegSemidef) :
    IsCondNegDef γ := fun n c x hc ↦ by
  simpa only [star_trivial, Matrix.of_apply, mul_right_comm _ (γ _)] using
    (Matrix.condNegSemidef_iff_finite_sum.mp h).2 x c hc

/-- The translation-invariant kernel `(s, t) ↦ γ (s - t)` is conditionally negative semidefinite
if and only if `γ` is conditionally negative definite and even. -/
theorem condNegSemidef_iff_isCondNegDef_and_even :
    (Matrix.of fun s t ↦ γ (s - t)).CondNegSemidef ↔ IsCondNegDef γ ∧ Function.Even γ := by
  refine ⟨fun h ↦ ⟨.of_condNegSemidef h, fun s ↦ ?_⟩, fun h ↦ h.1.condNegSemidef h.2⟩
  simpa using h.isHermitian.apply s 0

/-- **Centring criterion** for even functions: an even `γ` is conditionally negative definite if
and only if the kernel `(s, t) ↦ γ s + γ t - γ (s - t) - γ 0` is positive semidefinite. -/
theorem isCondNegDef_iff_posSemidef_centered (heven : Function.Even γ) :
    IsCondNegDef γ ↔ (Matrix.of fun s t ↦ γ s + γ t - γ (s - t) - γ 0).PosSemidef := by
  have hψ : (Matrix.of fun s t ↦ γ (s - t)).IsHermitian := Matrix.IsHermitian.ext fun s t ↦ by
    simpa only [Matrix.of_apply, star_trivial, neg_sub] using (heven (t - s)).symm
  rw [← and_iff_left (a := IsCondNegDef γ) heven, ← condNegSemidef_iff_isCondNegDef_and_even,
    hψ.condNegSemidef_iff_posSemidef_centered 0]
  simp only [Matrix.of_apply, sub_zero, zero_sub, heven _]

/-- **Schoenberg's theorem** for functions on an additive group: an even real function `γ` is
conditionally negative definite if and only if `exp (-t γ)` is positive definite for every
`t > 0`. -/
theorem isCondNegDef_iff_forall_isPositiveDefiniteSub_exp (heven : Function.Even γ) :
    IsCondNegDef γ ↔
      ∀ t : ℝ, 0 < t → IsPositiveDefiniteSub fun h ↦ (Real.exp (-t * γ h) : ℂ) := by
  have h : IsCondNegDef γ ↔
      ((Matrix.of fun s t ↦ γ (s - t)).map (RCLike.ofReal : ℝ → ℂ)).CondNegSemidef := by
    rw [Matrix.condNegSemidef_map_ofReal_iff, condNegSemidef_iff_isCondNegDef_and_even,
      and_iff_left heven]
  rw [h, Matrix.condNegSemidef_iff_forall_posSemidef_cexp_neg_mul]
  refine forall₂_congr fun t _ ↦ ?_
  rw [isPositiveDefiniteSub_iff_posSemidef]
  refine iff_of_eq (congrArg Matrix.PosSemidef ?_)
  ext s u
  simp

/-- On a real inner product space, `h ↦ ‖h‖ ^ α` is conditionally negative definite for
`0 ≤ α ≤ 2`. The range `0 < α ≤ 2` gives the power variograms; at `α = 0` the function is
constant `1`. -/
theorem isCondNegDef_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) : IsCondNegDef fun h : E ↦ ‖h‖ ^ α :=
  .of_condNegSemidef (Matrix.condNegSemidef_norm_sub_rpow id hα₀ hα₂)

/-- On a real inner product space, whose norm may be a seminorm, the powered exponential kernel
`exp (-c ‖s - t‖ ^ α)` is positive semidefinite for `c ≥ 0` and `0 ≤ α ≤ 2`. The case `α = 1` is the
exponential covariance. -/
theorem posSemidef_exp_neg_mul_norm_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c α : ℝ} (hc : 0 ≤ c) (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) :
    (Matrix.of fun s t : E ↦ Real.exp (-(c * ‖s - t‖ ^ α))).PosSemidef := by
  -- The norm of `s - t` is that of its class in the separation quotient.
  have hN := Matrix.condNegSemidef_norm_sub_rpow (SeparationQuotient.mk (X := E)) hα₀ hα₂
  have h := ((Matrix.condNegSemidef_map_ofReal_iff.2 hN).posSemidef_cexp_neg_mul hc).map_re
  convert h using 1
  ext s t
  simp [← SeparationQuotient.mk_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

end TauCeti
