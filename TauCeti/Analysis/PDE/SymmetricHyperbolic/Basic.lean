/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Symbol
import TauCeti.Topology.Instances.Matrix

/-!
# Linear symmetric hyperbolic systems

A linear system on spacetime has a time coefficient, one coefficient for each spatial derivative,
and a zeroth-order coefficient. Symmetric hyperbolicity requires symmetry of the principal
coefficients and a uniform positive lower bound for the time coefficient. The principal symbol pairs
the principal coefficients with a spacetime covector (`LinearSystem.symbol`). A classical solution
is jointly `C¹` on the closed time slab and satisfies the forced equation on its interior.
Symmetric hyperbolicity makes the time coefficient positive definite, and a change of unknown
`u = P v` yields the expression with coefficients `A0 * P`, `A j * P` and a collected
zeroth-order coefficient. If the coefficients are continuous, the source of a classical solution
extends continuously from the open slab to the closed one.

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954), p. 348.
* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a).

## Acknowledgments

The closure lemmas for classical solutions and the time- and space-slice differentiability
interface follow Kim Morrison's earlier implementation of this roadmap section,
https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/8002.
-/

public section

open Filter Function Matrix Set
open scoped ContDiff Topology

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- The entrywise time derivative of a matrix coefficient. -/
noncomputable def matDt
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ deriv (fun s ↦ M s x a b) t

/-- Evaluate the time derivative at a matrix entry. -/
@[simp] theorem matDt_apply
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    matDt M t x a b = deriv (fun s ↦ M s x a b) t := by
  rw [matDt, Matrix.of_apply]

/-- The entrywise time derivative of a jointly `C¹` matrix coefficient is jointly continuous. -/
theorem continuous_matDt
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ matDt M p.1 p.2 := by
  have hD := (hM.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1 : ℝ), 0)))
  refine continuous_matrix fun a b ↦ ?_
  convert (continuous_apply b).comp ((continuous_apply a).comp hD) using 1
  ext p
  have h := TauCeti.hasDerivAt_slice_left ((hM.differentiable one_ne_zero) (p.1, p.2))
  simp only [Function.comp_apply, matDt_apply]
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h a) b).deriv

/-- The entrywise derivative of a matrix coefficient in spatial coordinate `j`. -/
noncomputable def matDx
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (j : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ M t y a b) x (EuclideanSpace.single j 1)

/-- Evaluate the spatial derivative at a matrix entry. -/
@[simp] theorem matDx_apply
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (j : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    matDx M j t x a b = fderiv ℝ (fun y ↦ M t y a b) x (EuclideanSpace.single j 1) := by
  rw [matDx, Matrix.of_apply]

/-- The entrywise time derivative of a matrix coefficient that is differentiable at `(t, x)` is its
derivative there applied to `(1, 0)`. -/
theorem matDt_eq_fderiv_apply
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hM : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) (t, x)) :
    matDt M t x =
      of (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) (t, x) (1, 0)) := by
  have h := TauCeti.hasDerivAt_slice_left hM
  ext a b
  rw [matDt_apply, of_apply]
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h a) b).deriv

/-- The entrywise derivative in spatial coordinate `j` of a matrix coefficient that is
differentiable at `(t, x)` is its derivative there applied to `(0, eⱼ)`. -/
theorem matDx_eq_fderiv_apply
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hM : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) (t, x))
    (j : Fin n) :
    matDx M j t x =
      of (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) (t, x)
        (0, EuclideanSpace.single j 1)) := by
  ext a b
  have h := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hM.hasFDerivAt_slice_snd a) b
  simp only [of_symm_apply] at h
  rw [matDx_apply, h.fderiv]
  simp

/-- The entrywise spatial derivatives of a jointly `C¹` matrix coefficient are jointly
continuous. -/
theorem continuous_matDx
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2)) (j : Fin n) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ matDx M j p.1 p.2 := by
  simp only [matDx_eq_fderiv_apply (hM.differentiable one_ne_zero _)]
  exact (hM.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The time derivative of a constant matrix coefficient vanishes. -/
@[simp] theorem matDt_const (M : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matDt (fun _ _ ↦ M) t x = 0 := by
  ext a b
  simp

/-- The spatial derivatives of a constant matrix coefficient vanish. -/
@[simp] theorem matDx_const (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matDx (fun _ _ ↦ M) j t x = 0 := by
  ext a b
  simp

/-- The time derivative of a constant multiple of a matrix coefficient. -/
@[simp] theorem matDt_const_smul (c : ℝ)
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matDt (fun t x ↦ c • M t x) t x = c • matDt M t x := by
  ext a b
  simp only [matDt_apply, Matrix.smul_apply, smul_eq_mul, deriv_const_mul_field]

/-- The spatial derivatives of a constant multiple of a matrix coefficient. -/
@[simp] theorem matDx_const_smul (c : ℝ)
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (j : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matDx (fun t x ↦ c • M t x) j t x = c • matDx M j t x := by
  ext a b
  simp only [matDx_apply, Matrix.smul_apply]
  exact congr($(fderiv_const_smul_field (𝕜 := ℝ) (f := fun y ↦ M t y a b) c) x
    (EuclideanSpace.single j 1))

/-- Coefficients of a first-order linear system for `N` unknowns in `n` spatial dimensions. -/
@[ext] structure LinearSystem (n N : ℕ) where
  /-- The time derivative coefficient. -/
  A0 : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ
  /-- The spatial derivative coefficients. -/
  A : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ
  /-- The zeroth-order coefficient. -/
  B : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ

/-- Apply the differential expression of the linear system to a spacetime function. -/
noncomputable def LinearSystem.apply (S : LinearSystem n N)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ :=
  S.A0 t x *ᵥ deriv (fun s ↦ u s x) t +
    (∑ j : Fin n, S.A j t x *ᵥ fderiv ℝ (u t) x (EuclideanSpace.single j 1)) +
    S.B t x *ᵥ u t x

/-- The pointwise equation for the linear differential expression. -/
theorem LinearSystem.apply_def (S : LinearSystem n N)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    S.apply u t x =
      S.A0 t x *ᵥ deriv (fun s ↦ u s x) t +
        (∑ j : Fin n, S.A j t x *ᵥ fderiv ℝ (u t) x (EuclideanSpace.single j 1)) +
        S.B t x *ᵥ u t x := by
  rw [LinearSystem.apply]

/-- The differential expression annihilates the zero function. -/
@[simp] theorem LinearSystem.apply_zero (S : LinearSystem n N)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : S.apply 0 t x = 0 := by
  simp [LinearSystem.apply]

/-- The principal coefficients are symmetric and the time coefficient is uniformly
bounded below by the given positive constant in quadratic form. -/
def LinearSystem.IsSymmetricHyperbolic (S : LinearSystem n N) (lowerBound : ℝ) : Prop :=
  0 < lowerBound ∧ ∀ t x, (S.A0 t x).IsSymm ∧ (∀ j, (S.A j t x).IsSymm) ∧
    ∀ ξ : Fin N → ℝ, lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)

/-- Unfolding symmetric hyperbolicity gives the coefficient symmetry and quadratic-form bound. -/
theorem LinearSystem.isSymmetricHyperbolic_iff (S : LinearSystem n N) (lowerBound : ℝ) :
    S.IsSymmetricHyperbolic lowerBound ↔
      0 < lowerBound ∧ ∀ t x, (S.A0 t x).IsSymm ∧ (∀ j, (S.A j t x).IsSymm) ∧
        ∀ ξ : Fin N → ℝ, lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ) :=
  Iff.rfl

/-- Symmetric hyperbolicity with constant `lowerBound` makes `A0 - lowerBound • 1` positive
semidefinite at every point. -/
theorem LinearSystem.IsSymmetricHyperbolic.posSemidef_sub {S : LinearSystem n N}
    {lowerBound : ℝ} (hS : S.IsSymmetricHyperbolic lowerBound) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (S.A0 t x - lowerBound • 1).PosSemidef := by
  obtain ⟨-, hco⟩ := (S.isSymmetricHyperbolic_iff lowerBound).mp hS
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((hco t x).1.sub (isSymm_one.smul lowerBound))) fun ξ ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact (hco t x).2.2 ξ

/-- Under symmetric hyperbolicity the time coefficient is positive definite at every point. -/
theorem LinearSystem.IsSymmetricHyperbolic.posDef_A0 {S : LinearSystem n N}
    {lowerBound : ℝ} (hS : S.IsSymmetricHyperbolic lowerBound) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (S.A0 t x).PosDef := by
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add (hS.posSemidef_sub t x)
    (Matrix.PosDef.one.smul ((S.isSymmetricHyperbolic_iff lowerBound).mp hS).1)

/-- Under symmetric hyperbolicity the quadratic form of the time coefficient is nonnegative. -/
theorem LinearSystem.IsSymmetricHyperbolic.dotProduct_A0_nonneg {S : LinearSystem n N}
    {lowerBound : ℝ} (hS : S.IsSymmetricHyperbolic lowerBound) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin N → ℝ) : 0 ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ) := by
  simpa only [star_trivial] using (hS.posDef_A0 t x).posSemidef.dotProduct_mulVec_nonneg ξ

/-- The bound of the spatial principal symbol by the time coefficient with constant `c`. -/
def LinearSystem.IsPropagationSpeed (S : LinearSystem n N) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ t x (direction : EuclideanSpace ℝ (Fin n)), ‖direction‖ ≤ 1 →
    ∀ ξ : Fin N → ℝ,
      |ξ ⬝ᵥ ((∑ j : Fin n, direction j • S.A j t x) *ᵥ ξ)| ≤ c * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))

/-- A propagation speed bounds the spatial symbol in every direction of norm at most one. -/
theorem LinearSystem.isPropagationSpeed_iff (S : LinearSystem n N) (c : ℝ) :
    S.IsPropagationSpeed c ↔
      0 ≤ c ∧ ∀ t x (direction : EuclideanSpace ℝ (Fin n)), ‖direction‖ ≤ 1 →
        ∀ ξ : Fin N → ℝ,
          |ξ ⬝ᵥ ((∑ j : Fin n, direction j • S.A j t x) *ᵥ ξ)| ≤
            c * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) :=
  Iff.rfl

/-- A propagation speed is nonnegative. -/
theorem LinearSystem.IsPropagationSpeed.nonneg {S : LinearSystem n N} {c : ℝ}
    (hc : S.IsPropagationSpeed c) : 0 ≤ c :=
  ((S.isPropagationSpeed_iff c).1 hc).1

/-- A speed `c` bounds the spatial part of the symbol from below:
`0 ≤ c ⟪A⁰ξ, ξ⟫ + Σⱼ wⱼ ⟪Aʲξ, ξ⟫` for every direction `‖w‖ ≤ 1`. -/
theorem LinearSystem.IsPropagationSpeed.dotProduct_add_sum_nonneg {S : LinearSystem n N} {c : ℝ}
    (hc : S.IsPropagationSpeed c) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) (ξ : Fin N → ℝ) :
    0 ≤ c * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) + ∑ j, w j * (ξ ⬝ᵥ (S.A j t x *ᵥ ξ)) := by
  have h := ((S.isPropagationSpeed_iff c).1 hc).2 t x w hw ξ
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h
  linarith [neg_abs_le (∑ j, w j * (ξ ⬝ᵥ (S.A j t x *ᵥ ξ)))]

/-- The principal symbol `ζ₀ A⁰(t, x) + Σⱼ ζⱼ Aʲ(t, x)` of a linear system at a point, for a
spacetime covector `ζ`. -/
noncomputable def LinearSystem.symbol (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  firstOrderSymbol (S.A0 t x) (fun j ↦ S.A j t x) ζ

/-- The defining formula of the principal symbol. -/
theorem LinearSystem.symbol_def (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    S.symbol t x ζ = ζ (1, 0) • S.A0 t x + ∑ j, ζ (0, EuclideanSpace.single j 1) • S.A j t x := by
  rw [LinearSystem.symbol, firstOrderSymbol_def]

/-- The symbol is additive in the covector. -/
@[simp]
theorem LinearSystem.symbol_add (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ η : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    S.symbol t x (ζ + η) = S.symbol t x ζ + S.symbol t x η :=
  firstOrderSymbol_add _ _ ζ η

/-- The symbol commutes with scalar multiplication of covectors. -/
@[simp]
theorem LinearSystem.symbol_smul (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    S.symbol t x (r • ζ) = r • S.symbol t x ζ :=
  firstOrderSymbol_smul _ _ r ζ

/-- The symbol of the zero covector vanishes. -/
@[simp]
theorem LinearSystem.symbol_zero (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    S.symbol t x 0 = 0 :=
  firstOrderSymbol_zero _ _

/-- The symbol of a negated covector is the negated symbol. -/
@[simp]
theorem LinearSystem.symbol_neg (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    S.symbol t x (-ζ) = -S.symbol t x ζ :=
  firstOrderSymbol_neg _ _ ζ

/-- The quadratic form of the principal symbol. -/
theorem LinearSystem.dotProduct_symbol_mulVec (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ S.symbol t x ζ *ᵥ ξ = ζ (1, 0) * (ξ ⬝ᵥ S.A0 t x *ᵥ ξ) +
      ∑ j, ζ (0, EuclideanSpace.single j 1) * (ξ ⬝ᵥ S.A j t x *ᵥ ξ) :=
  dotProduct_firstOrderSymbol_mulVec _ _ ζ ξ

/-- A classical solution with source `F` has joint `C¹` regularity on the closed slab and
satisfies the equation pointwise on the open slab. -/
def LinearSystem.IsClassicalSolution (S : LinearSystem n N)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) : Prop :=
  ContDiffOn ℝ 1 (uncurry u) ((Icc 0 T) ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, S.apply u t x = F t x

/-- Unfolding a classical solution gives regularity on the closed slab and the equation
in the open slab. -/
theorem LinearSystem.isClassicalSolution_iff (S : LinearSystem n N)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) :
    S.IsClassicalSolution F T u ↔
      ContDiffOn ℝ 1 (uncurry u) ((Icc 0 T) ×ˢ univ) ∧
        ∀ t ∈ Ioo 0 T, ∀ x, S.apply u t x = F t x :=
  Iff.rfl

/-- Shortening the time interval preserves classical solutions. -/
theorem LinearSystem.IsClassicalSolution.mono {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T T' : ℝ}
    (hu : S.IsClassicalSolution F T u) (hT : T' ≤ T) : S.IsClassicalSolution F T' u :=
  ⟨hu.1.mono (Set.prod_mono (Icc_subset_Icc_right hT) Subset.rfl),
    fun t ht ↦ hu.2 t (Ioo_subset_Ioo_right hT ht)⟩

/-- The differential expression is additive at a point where both functions have the required
partial derivatives. -/
theorem LinearSystem.apply_add (S : LinearSystem n N)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hux : DifferentiableAt ℝ (u t) x) (hvx : DifferentiableAt ℝ (v t) x) :
    S.apply (fun s y ↦ u s y + v s y) t x = S.apply u t x + S.apply v t x := by
  simp only [LinearSystem.apply, deriv_fun_add hut hvt, fderiv_fun_add hux hvx,
    add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  abel

/-- The differential expression preserves differences of functions with the relevant partials. -/
theorem LinearSystem.apply_sub (S : LinearSystem n N)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hux : DifferentiableAt ℝ (u t) x) (hvx : DifferentiableAt ℝ (v t) x) :
    S.apply (fun s y ↦ u s y - v s y) t x = S.apply u t x - S.apply v t x := by
  simp only [LinearSystem.apply, deriv_fun_sub hut hvt, fderiv_fun_sub hux hvx,
    sub_apply, Matrix.mulVec_sub, Finset.sum_sub_distrib]
  abel

/-- The differential expression commutes with constant scalar multiplication, including
at points where a derivative takes its junk value. -/
theorem LinearSystem.apply_smul (S : LinearSystem n N)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    S.apply (fun s y ↦ c • u s y) t x = c • S.apply u t x := by
  have hx : fderiv ℝ (fun y ↦ c • u t y) x = c • fderiv ℝ (u t) x :=
    congrFun (fderiv_const_smul_field (f := u t) c) x
  simp only [LinearSystem.apply, deriv_fun_const_smul_field, hx,
    smul_apply, Matrix.mulVec_smul, Finset.smul_sum, smul_add]

/-- Change of unknown: applying the differential expression to `u = P v` gives the expression
with principal coefficients `A0 * P` and `A j * P` applied to `v`, whose zeroth-order coefficient
`A0 * matDt P + ∑ j, A j * matDx P j + B * P` collects the derivatives of the matrix field. -/
theorem LinearSystem.apply_mulVec (S : LinearSystem n N)
    (P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hPt : ∀ a b, DifferentiableAt ℝ (fun s ↦ P s x a b) t)
    (hPx : ∀ a b, DifferentiableAt ℝ (fun y ↦ P t y a b) x)
    (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hvx : DifferentiableAt ℝ (v t) x) :
    S.apply (fun s y ↦ P s y *ᵥ v s y) t x =
      (S.A0 t x * P t x) *ᵥ deriv (fun s ↦ v s x) t +
        (∑ j, (S.A j t x * P t x) *ᵥ fderiv ℝ (v t) x (EuclideanSpace.single j 1)) +
        (S.A0 t x * matDt P t x + ∑ j, S.A j t x * matDx P j t x + S.B t x * P t x) *ᵥ
          v t x := by
  have htime : deriv (fun s ↦ P s x *ᵥ v s x) t =
      matDt P t x *ᵥ v t x + P t x *ᵥ deriv (fun s ↦ v s x) t := by
    apply (Matrix.hasDerivAt_mulVec_of_entries (A := fun s ↦ P s x) ?_ hvt.hasDerivAt).deriv
    intro a b
    rw [matDt_apply]
    exact (hPt a b).hasDerivAt
  have hspace (j : Fin n) : fderiv ℝ (fun y ↦ P t y *ᵥ v t y) x (EuclideanSpace.single j 1) =
      matDx P j t x *ᵥ v t x + P t x *ᵥ fderiv ℝ (v t) x (EuclideanSpace.single j 1) := by
    rw [Matrix.fderiv_mulVec_apply hPx hvx, matDx]
  simp only [LinearSystem.apply_def, htime, hspace, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.sum_mulVec, Finset.sum_add_distrib]
  abel

/-- For a jointly differentiable function, the differential expression uses the joint
derivative in the time and spatial coordinate directions. -/
theorem LinearSystem.apply_eq_fderiv_uncurry (S : LinearSystem n N)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ (uncurry u) (t, x)) :
    S.apply u t x =
      S.A0 t x *ᵥ fderiv ℝ (uncurry u) (t, x) (1, 0) +
        (∑ j : Fin n, S.A j t x *ᵥ
          fderiv ℝ (uncurry u) (t, x) (0, EuclideanSpace.single j 1)) +
        S.B t x *ᵥ u t x := by
  simp only [LinearSystem.apply_def, TauCeti.fderiv_uncurry_apply hu,
    one_smul, zero_smul, map_zero, add_zero, zero_add]

/-- The zero profile solves the homogeneous equation. -/
theorem LinearSystem.isClassicalSolution_zero (S : LinearSystem n N) (T : ℝ) :
    S.IsClassicalSolution 0 T 0 :=
  ⟨contDiffOn_const, fun t _ x ↦ S.apply_zero t x⟩

namespace LinearSystem.IsClassicalSolution

variable {S : LinearSystem n N} {F G u v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
  {T t : ℝ}

/-- A classical solution is jointly continuously differentiable on its closed slab. -/
theorem contDiffOn (hu : S.IsClassicalSolution F T u) :
    ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) := hu.1

/-- A classical solution satisfies the equation at every point of the open slab. -/
theorem apply_eq (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : S.apply u t x = F t x := hu.2 t ht x

/-- The joint derivative exists at points in the open slab. -/
theorem differentiableAt_uncurry (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (uncurry u) (t, x) :=
  (hu.contDiffOn.contDiffAt
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)).differentiableAt one_ne_zero

/-- The time slice of a classical solution is differentiable on the open slab. -/
theorem differentiableAt_time (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (fun s ↦ u s x) t := by
  simpa using (TauCeti.hasDerivAt_slice_left (hu.differentiableAt_uncurry ht x)).differentiableAt

/-- The spatial slice of a classical solution is differentiable on the open slab. -/
theorem differentiableAt_space (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (u t) x := by
  simpa using (hu.differentiableAt_uncurry ht x).hasFDerivAt_slice_snd.differentiableAt

/-- The spatial slice of a classical solution at a time of the open slab is `C¹`. -/
theorem contDiff_space (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 1 (u t) :=
  contDiff_iff_contDiffAt.2 fun x ↦
    (hu.contDiffOn.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)

/-- For a classical solution `u`, every directional derivative of `u` in `(t, x)`, taken within the
closed slab, is continuous on the closed slab. -/
theorem continuousOn_fderivWithin_uncurry_apply (hu : S.IsClassicalSolution F T u) (hT : 0 < T)
    (v : ℝ × EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry u) (Icc 0 T ×ˢ univ) p v) (Icc 0 T ×ˢ univ) :=
  (hu.contDiffOn.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    le_rfl).clm_apply continuousOn_const

/-- The source of a classical solution agrees on the open slab with a function continuous on the
closed slab, when the coefficients are jointly continuous: there `F = S.apply u`, and the first
derivatives of `u` extend continuously to the closed slab. -/
theorem exists_continuousOn_eq_source (hu : S.IsClassicalSolution F T u)
    (hA0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 p.1 p.2)
    (hA : ∀ j, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A j p.1 p.2)
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ),
      ContinuousOn (uncurry G) (Icc 0 T ×ˢ univ) ∧ ∀ t ∈ Ioo 0 T, G t = F t := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, continuousOn_const, fun t ht ↦ absurd (ht.1.trans ht.2) hT.not_gt⟩
  let D := fderivWithin ℝ (uncurry u) (Icc 0 T ×ˢ univ)
  have hD := hu.continuousOn_fderivWithin_uncurry_apply hT
  refine ⟨fun t x ↦ S.A0 t x *ᵥ D (t, x) (1, 0) +
      (∑ j, S.A j t x *ᵥ D (t, x) (0, EuclideanSpace.single j 1)) + S.B t x *ᵥ u t x,
    ((hA0.continuousOn.matrix_mulVec (hD _)).add (continuousOn_finsetSum _ fun j _ ↦
      (hA j).continuousOn.matrix_mulVec (hD _))).add
      (hB.continuousOn.matrix_mulVec hu.contDiffOn.continuousOn),
    fun t ht ↦ funext fun x ↦ ?_⟩
  rw [← hu.apply_eq ht x, S.apply_eq_fderiv_uncurry (hu.differentiableAt_uncurry ht x)]
  simp only [D, fderivWithin_of_mem_nhds
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)]

/-- Adding classical solutions adds their forcing terms. -/
theorem add (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution G T v) :
    S.IsClassicalSolution (F + G) T (u + v) := by
  refine ⟨hu.contDiffOn.add hv.contDiffOn, ?_⟩
  intro t ht x
  exact (S.apply_add (hu.differentiableAt_time ht x) (hv.differentiableAt_time ht x)
    (hu.differentiableAt_space ht x) (hv.differentiableAt_space ht x)).trans
    (congrArg₂ (· + ·) (hu.apply_eq ht x) (hv.apply_eq ht x))

/-- Subtracting classical solutions subtracts their forcing terms. -/
theorem sub (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution G T v) :
    S.IsClassicalSolution (F - G) T (u - v) := by
  refine ⟨hu.contDiffOn.sub hv.contDiffOn, ?_⟩
  intro t ht x
  exact (S.apply_sub (hu.differentiableAt_time ht x) (hv.differentiableAt_time ht x)
    (hu.differentiableAt_space ht x) (hv.differentiableAt_space ht x)).trans
    (congrArg₂ (· - ·) (hu.apply_eq ht x) (hv.apply_eq ht x))

/-- Two classical solutions with the same forcing have a homogeneous difference. -/
theorem sub_of_same_source (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v) :
    S.IsClassicalSolution 0 T (u - v) := by
  simpa only [sub_self] using hu.sub hv

/-- Multiplying the solution by a scalar multiplies its forcing by the same scalar. -/
theorem smul (hu : S.IsClassicalSolution F T u) (c : ℝ) :
    S.IsClassicalSolution (c • F) T (c • u) := by
  refine ⟨hu.contDiffOn.const_smul c, ?_⟩
  intro t ht x
  exact (S.apply_smul u t x c).trans (congrArg (c • ·) (hu.apply_eq ht x))

/-- Negating the solution negates the forcing. -/
theorem neg (hu : S.IsClassicalSolution F T u) : S.IsClassicalSolution (-F) T (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

end LinearSystem.IsClassicalSolution

/-- A spatial quadratic-form bound of `M` gives propagation speed `√n * M / lowerBound`. -/
theorem LinearSystem.IsSymmetricHyperbolic.isPropagationSpeed_of_bound
    {n N : ℕ} {S : LinearSystem n N} {lowerBound M : ℝ}
    (hS : S.IsSymmetricHyperbolic lowerBound) (hM : 0 ≤ M)
    (hA : ∀ j t x (v : Fin N → ℝ), |v ⬝ᵥ (S.A j t x *ᵥ v)| ≤ M * (v ⬝ᵥ v)) :
    S.IsPropagationSpeed (Real.sqrt n * M / lowerBound) := by
  obtain ⟨hLower, hco⟩ := (S.isSymmetricHyperbolic_iff lowerBound).mp hS
  have hc : 0 ≤ Real.sqrt n * M / lowerBound :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) hLower.le
  apply (S.isPropagationSpeed_iff _).mpr
  refine ⟨hc, ?_⟩
  intro t x direction hd v
  have hsum : (∑ j : Fin n, |direction j|) ≤ Real.sqrt n := by
    simpa [Real.norm_eq_abs] using (PiLp.sum_norm_le_sqrt_card_mul_norm direction).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hd)
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  have hbound : |∑ j : Fin n, direction j • (v ⬝ᵥ (S.A j t x *ᵥ v))| ≤
      (∑ j : Fin n, |direction j|) * (M * (v ⬝ᵥ v)) := by
    simpa only [Real.norm_eq_abs] using norm_sum_smul_le_sum_norm_mul
      (s := Finset.univ) (a := fun j ↦ direction j) (u := fun j ↦ v ⬝ᵥ (S.A j t x *ᵥ v))
      fun j _ ↦ by simpa only [Real.norm_eq_abs] using hA j t x v
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  calc
    |∑ j : Fin n, direction j • (v ⬝ᵥ (S.A j t x *ᵥ v))| ≤ Real.sqrt n * (M * (v ⬝ᵥ v)) :=
      hbound.trans (mul_le_mul_of_nonneg_right hsum (mul_nonneg hM hv))
    _ = (Real.sqrt n * M / lowerBound) * (lowerBound * (v ⬝ᵥ v)) := by
      field_simp [hLower.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hco t x).2.2 v) hc

end TauCeti.SymmetricHyperbolic
