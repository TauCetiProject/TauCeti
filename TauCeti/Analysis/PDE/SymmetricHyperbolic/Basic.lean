/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext

/-!
# Linear symmetric hyperbolic systems

A linear system on spacetime has a time coefficient, one coefficient for each spatial derivative,
and a zeroth-order coefficient. Symmetric hyperbolicity requires symmetry of the principal
coefficients and a uniform positive lower bound for the time coefficient. A classical solution
is jointly `C¹` on the closed time slab and satisfies the forced equation on its interior.

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954), p. 348.
* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a).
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
  have ht : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hx := hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have ht' : deriv (fun s ↦ u s x) t = fderiv ℝ (uncurry u) (t, x) (1, 0) :=
    by simpa only [Function.comp_def, uncurry_apply_pair] using
      (hu.hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hx' : fderiv ℝ (u t) x =
      fderiv ℝ (uncurry u) (t, x) ∘SL ContinuousLinearMap.inr ℝ ℝ _ :=
    by simpa only [Function.comp_def, uncurry_apply_pair] using hx.fderiv
  simp only [LinearSystem.apply, ht', hx', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- Two classical solutions with the same forcing have a homogeneous difference. -/
theorem LinearSystem.IsClassicalSolution.sub
    {S : LinearSystem n N} {F u v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    {T : ℝ} (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v) :
    S.IsClassicalSolution 0 T (fun s y ↦ u s y - v s y) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro t ht x
  have hpartials {w : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
      (hw : ContDiffOn ℝ 1 (uncurry w) (Icc 0 T ×ˢ univ)) :
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧ DifferentiableAt ℝ (w t) x := by
    have hopen : (Ioo 0 T ×ˢ univ : Set (ℝ × EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
    have hdWithin := hw.differentiableOn one_ne_zero (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
    have hd : DifferentiableAt ℝ (uncurry w) (t, x) :=
      hdWithin.differentiableAt (mem_of_superset hopen (prod_mono Ioo_subset_Icc_self Subset.rfl))
    constructor
    · simpa only [Function.comp_def, uncurry_apply_pair] using
        hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
    · simpa only [Function.comp_def, uncurry_apply_pair] using
        hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  obtain ⟨hut, hux⟩ := hpartials hu.1
  obtain ⟨hvt, hvx⟩ := hpartials hv.1
  rw [S.apply_sub hut hvt hux hvx, hu.2 t ht x, hv.2 t ht x, sub_self]
  rfl

end TauCeti.SymmetricHyperbolic
