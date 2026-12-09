/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.InnerProduct
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Twisted lattices of level forms

For lifts with values in spaces of level forms, put one copy of the coefficient Gram matrix at
each double coset. At free levels with unitary coefficient action this represents the class-sum
inner product (`Representation.inner_levelFormsInnerProductCore_eq_doubleCosetClassSum`). Local
integrality can be tested on the coefficient coordinates of the values of the lifts. At the
trivial twist, the conjugated squared norm is the sum of the conjugated coefficient norms.

This is the class-sum construction used in `New.Data.targetLattice` in
`grh/src/New/Reduction/IntegralTargetForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T V : Type*} [One T] [AddCommMonoid V] [Module ℂ V]
variable {G M I : T → Type*} [∀ t, Group (G t)] [∀ t, NormedAddCommGroup (M t)]
  [∀ t, InnerProductSpace ℂ (M t)] [∀ t, Fintype (I t)]
variable {J : ∀ t, Subgroup (G t)} (Γ : ∀ t, Subgroup (G t))
  (ρ : ∀ t, Representation ℂ ((J t)ᵐᵒᵖ) (M t))

variable [∀ t, Fintype (DoubleCoset.Quotient (Γ t : Set (G t)) (J t))]
variable [∀ t, DecidableEq (DoubleCoset.Quotient (Γ t : Set (G t)) (J t))]
variable (c : ∀ t, DoubleCoset.Quotient (Γ t : Set (G t)) (J t) → G t)
  (hc : ∀ t q, DoubleCoset.mk (Γ t) (J t) (c t q) = q)
variable (lift : ∀ t, V →ₗ[ℂ] Representation.levelForms (ρ t) (Γ t))
  (allowed : T → Nat.Primes → Prop)
variable (e : ∀ t, M t →ₗ[ℂ] (I t → ℂ)) (Q : ∀ t, Matrix (I t) (I t) ℚ)
variable (hpos : ((Q 1).map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ t (x y : M t), ⟪x, y⟫_ℂ = star (e t x) ⬝ᵥ ((Q t).map (algebraMap ℚ ℂ) *ᵥ e t y))
  (hQ : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
    ∀ i j, algebraMap ℚ ℂ (Q t i j) ∈ ι.integers)

local notation "Classes" => (fun t ↦ DoubleCoset.Quotient (Γ t : Set (G t)) (J t))
local notation "Forms" => (fun t ↦ (Representation.levelForms (ρ t) (Γ t) : Type _))
local notation "core" =>
  (fun t ↦ Representation.levelFormsInnerProductCore (ρ t) (Γ t) (c t) (hc t))
local notation "coord" => (fun t ↦ Representation.levelFormsValueCoord (ρ t) (Γ t) (c t) (e t))
local notation "gram" => (fun t ↦ (1 : Matrix (Classes t) (Classes t) ℚ) ⊗ₖ Q t)
local notation "evalNorms" => (fun t ↦ InnerProductSpace.Core.toNormedAddCommGroup (cd := core t))
local notation "evalInner" =>
  (fun t ↦ InnerProductSpace.ofCore (InnerProductSpace.Core.toCore (core t)))

/-- The twisted lattice for lifts valued in level forms with the unweighted inner product at
chosen representatives. At free levels with unitary coefficient action this is the class-sum
inner product. The lift is integral at a place if its value coordinates there are integral.
To use APIs that synthesize the target norms and inner products, install them locally from
`Representation.levelFormsInnerProductCore` for each twist. -/
noncomputable def ofClassSum :
    @TwistedLattice T _ Forms (Classes 1 × I 1) V _ evalNorms evalInner _ _ := by
  letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
  letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
  refine ofIntegralGram lift allowed coord gram ?_ ?_ ?_
  · rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.PosDef.one.kronecker hpos
  · intro t f g
    rw [Representation.inner_levelFormsInnerProductCore]
    exact (ρ t).levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
      (Γ t) (c t) (e t) (Q t) (hinner t) f g
  · intro t ι ht i j
    by_cases h : i.1 = j.1
    · simpa [Matrix.kronecker_apply, Matrix.one_apply, h] using hQ t ι ht i.2 j.2
    · simp [h]

local notation "L" => ofClassSum Γ ρ c hc lift allowed e Q hpos hinner hQ

/-- The twisted lattice has the original lifts. -/
@[simp] theorem ofClassSum_lift (t : T) :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    (L).lift t = lift t := by simp [ofClassSum]

/-- Allowed twists are unchanged. -/
@[simp] theorem ofClassSum_allowed :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    (L).allowed = allowed := by simp [ofClassSum]

/-- The reference coordinates record the coefficient coordinates at every class representative. -/
@[simp] theorem ofClassSum_coord :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    (L).coord = coord 1 := by simp [ofClassSum]

/-- Each reference class contributes one copy of the coefficient Gram matrix. -/
@[simp] theorem ofClassSum_gram :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    (L).gram = gram 1 := by simp [ofClassSum]

/-- For an allowed twist, local integrality amounts to integrality of all value coordinates. -/
@[simp] theorem mem_integral_ofClassSum_iff (t : T) (ι : PrimePadicIso)
    {f : Forms t} :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    ∀ ht : (L).allowed t ι.primeIndex,
    f ∈ (L).integral t ι ht ↔ ∀ q i, e t ((f : G t → M t) (c t q)) i ∈ ι.integers := by
  let : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
  let : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
  intro ht
  unfold ofClassSum at ht ⊢
  rw [mem_integral_ofIntegralGram_iff]
  simp only [Prod.forall, Representation.levelFormsValueCoord_apply]

/-- On the common source, local integrality is tested at every allowed twist and every class
representative. -/
theorem mem_integralVectors_ofClassSum_iff (ι : PrimePadicIso) {x : V} :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    x ∈ (L).integralVectors ι ↔ ∀ t, allowed t ι.primeIndex →
      ∀ q i, e t ((lift t x : G t → M t) (c t q)) i ∈ ι.integers := by
  simp only [mem_integralVectors_iff, ofClassSum_lift, mem_integral_ofClassSum_iff,
    ofClassSum_allowed]

/-- The conjugated squared norm adds the Gram norms of the conjugated coefficient vectors of
the distinguished lift, without stabilizer denominators. -/
theorem normSqAt_ofClassSum (σ : ℂ ≃+* ℂ) (x : V) :
    letI : ∀ t, NormedAddCommGroup (Forms t) := evalNorms
    letI : ∀ t, InnerProductSpace ℂ (Forms t) := evalInner
    let v := fun q i ↦ σ (e 1 ((lift 1 x : G 1 → M 1) (c 1 q)) i)
    (L).normSqAt σ x = ∑ q, (star (v q) ⬝ᵥ ((Q 1).map (algebraMap ℚ ℂ) *ᵥ v q)).re := by
  simp only [normSqAt_def, ofClassSum_lift, ofClassSum_coord, ofClassSum_gram,
    Representation.levelFormsValueCoord_apply, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.dotProduct_one_kronecker_mulVec,
    Complex.re_sum, Pi.star_def]

end TauCeti.TwistedLattice
