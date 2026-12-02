/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.Metric
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Twisted lattices of class-sum level forms

For each twist, transport a lift with values in level forms to the ℓ² space of its values at
double coset representatives. An integral coefficient Gram matrix gives an integral pairing on
this space: there is one block for each class, without stabilizer denominators. The resulting
twisted lattice tests integrality in the coefficient coordinates at those representatives and
computes conjugate norms on the untwisted lift.

This is the class-sum construction of `New.Data.targetLattice` in
[grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Matrix MulOpposite Representation
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T V : Type*} [One T] [AddCommMonoid V] [Module ℂ V]
  {G M I : T → Type*} [∀ t, Group (G t)] [∀ t, NormedAddCommGroup (M t)]
  [∀ t, InnerProductSpace ℂ (M t)] [∀ t, Fintype (I t)]
  {J Γ : ∀ t, Subgroup (G t)}

variable [∀ t, Fintype (DoubleCoset.Quotient (Γ t : Set (G t)) (J t))]
  [∀ t, DecidableEq (DoubleCoset.Quotient (Γ t : Set (G t)) (J t))]
  (ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ (M t))
  (c : ∀ t, DoubleCoset.Quotient (Γ t : Set (G t)) (J t) → G t)
  (hc : ∀ t q, DoubleCoset.mk (Γ t) (J t) (c t q) = q)
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms (Γ t)) (allowed : T → Nat.Primes → Prop)
  (e : ∀ t, M t →ₗ[ℂ] (I t → ℂ)) (Q : ∀ t, Matrix (I t) (I t) ℤ)
  (hpos : ((Q 1).map (algebraMap ℤ ℂ)).PosDef)
  (hinner : ∀ t (x y : M t), ⟪x, y⟫_ℂ = star (e t x) ⬝ᵥ ((Q t).map (algebraMap ℤ ℂ) *ᵥ e t y))

/-- The twisted lattice of a family of lifts to level forms with the unweighted class-sum
metric. Each target has its own level, representatives and coefficient coordinates. At a free
level with a unitary coefficient action the metric is the intrinsic class-sum metric. -/
noncomputable def ofLevelForms :
    TwistedLattice (fun t ↦ (ρ t).levelFormsClassSumSpace (Γ t) (c t))
      (DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1) × I 1) V := by
  let E := fun t ↦ (ρ t).levelFormsClassSumEquiv (Γ t) (c t) (hc t)
  let C := fun t ↦ DoubleCoset.Quotient (Γ t : Set (G t)) (J t)
  let A : ∀ t, Matrix (C t × I t) (C t × I t) ℚ := fun t ↦
    (1 : Matrix (C t) (C t) ℚ) ⊗ₖ (Q t).map (algebraMap ℤ ℚ)
  have hcast (t : T) : ((Q t).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) =
      (Q t).map (algebraMap ℤ ℂ) := by ext i j; simp
  refine ofIntegralGram (fun t ↦ (E t).toLinearMap.comp (lift t)) allowed
    (fun t ↦ ((ρ t).levelFormsValueCoord (Γ t) (c t) (e t)).comp (E t).symm.toLinearMap)
    A ?_ ?_ ?_
  · dsimp only [A]
    rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _), hcast]
    exact Matrix.PosDef.one.kronecker hpos
  · intro t x y
    obtain ⟨f, rfl⟩ := (E t).surjective x
    obtain ⟨g, rfl⟩ := (E t).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [(ρ t).levelFormsClassSumEquiv_inner_sum]
    exact (ρ t).levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
      (Γ t) (c t) (e t) ((Q t).map (algebraMap ℤ ℚ)) (by simpa only [hcast] using hinner t) f g
  · intro t ι _ i j
    by_cases hij : i.1 = j.1
    · simp [A, Matrix.one_apply, hij]
    · simp [A, hij]

/-- The lattice uses exactly the supplied twist rule. -/
@[simp] theorem ofLevelForms_allowed :
    (ofLevelForms ρ c hc lift allowed e Q hpos hinner).allowed = allowed := by
  rw [ofLevelForms, ofIntegralGram_allowed]

/-- The lifted vector represents the prescribed level form in its class-sum space. -/
@[simp] theorem ofLevelForms_lift (t : T) (v : V) :
    (ofLevelForms ρ c hc lift allowed e Q hpos hinner).lift t v =
      (ρ t).levelFormsClassSumEquiv (Γ t) (c t) (hc t) (lift t v) := by
  rw [ofLevelForms, ofIntegralGram_lift]
  exact LinearMap.comp_apply _ _ _

/-- The archimedean coordinates are the coefficients of the untwisted class values. -/
@[simp] theorem ofLevelForms_coord (w : (ρ 1).levelFormsClassSumSpace (Γ 1) (c 1))
    (q : DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1)) (i : I 1) :
    (ofLevelForms ρ c hc lift allowed e Q hpos hinner).coord w (q, i) = e 1 (w q) i := by
  rw [ofLevelForms, ofIntegralGram_coord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    levelFormsValueCoord_apply, ← levelFormsClassSumEquiv_apply (hc := hc 1),
    LinearEquiv.apply_symm_apply]

/-- The rational Gram matrix has one copy of the untwisted coefficient Gram matrix per class. -/
@[simp] theorem ofLevelForms_gram :
    let C := DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1)
    (ofLevelForms ρ c hc lift allowed e Q hpos hinner).gram =
      (1 : Matrix C C ℚ) ⊗ₖ (Q 1).map (algebraMap ℤ ℚ) := by
  rw [ofLevelForms, ofIntegralGram_gram]

/-- A class-sum vector is integral if and only if its coefficient coordinates are integral in
all classes. -/
@[simp] theorem mem_integral_ofLevelForms_iff (t : T) (ι : PrimePadicIso)
    (ht : (ofLevelForms ρ c hc lift allowed e Q hpos hinner).allowed t ι.primeIndex)
    {w : (ρ t).levelFormsClassSumSpace (Γ t) (c t)} :
    w ∈ (ofLevelForms ρ c hc lift allowed e Q hpos hinner).integral t ι ht ↔
      ∀ q i, e t (w q) i ∈ ι.integers := by
  obtain ⟨f, rfl⟩ := ((ρ t).levelFormsClassSumEquiv (Γ t) (c t) (hc t)).surjective w
  simp only [ofLevelForms, mem_integral_ofIntegralGram_iff, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Prod.forall, levelFormsValueCoord_apply,
    levelFormsClassSumEquiv_apply]

/-- The conjugate squared norm is the sum of the coefficient Gram norms of the conjugated
coordinates of the untwisted lift at the chosen representatives. -/
theorem ofLevelForms_normSqAt (σ : ℂ ≃+* ℂ) (v : V) :
    (ofLevelForms ρ c hc lift allowed e Q hpos hinner).normSqAt σ v =
      ∑ q, let w := fun i ↦ σ (e 1 ((lift 1 v : G 1 → M 1) (c 1 q)) i)
           (star w ⬝ᵥ ((Q 1).map (algebraMap ℤ ℂ) *ᵥ w)).re := by
  rw [normSqAt_def]
  let C := DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1)
  have hgram : (ofLevelForms ρ c hc lift allowed e Q hpos hinner).gram.map (algebraMap ℚ ℂ) =
      (1 : Matrix C C ℂ) ⊗ₖ (Q 1).map (algebraMap ℤ ℂ) := by
    rw [ofLevelForms_gram, Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  rw [hgram, Matrix.dotProduct_one_kronecker_mulVec, Complex.re_sum]
  simp only [Pi.star_def, ofLevelForms_coord, ofLevelForms_lift, levelFormsClassSumEquiv_apply]

end TauCeti.TwistedLattice
