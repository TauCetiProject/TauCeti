/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.InnerProduct
import TauCeti.RepresentationTheory.LevelForms.ClassSum

/-!
# Twisted lattices of lifts to level forms

At the last level of a theta-lift chain one uses the unweighted class sum when the stabilizers
are trivial. An integral coefficient Gram matrix then gives an integral class Gram matrix by
repeating it once for each class. The twisted lattice can test integrality just by taking
coefficient coordinates of each lift at the chosen representatives. At infinity it uses those
same coordinates for the distinguished lift, even after applying a field automorphism.

This is the class-sum construction in `New.Data.targetLattice` of
`New/Reduction/IntegralTargetForms.lean` in [grh-lean](https://github.com/lsernau/grh-lean),
under `grh/src` at revision `72fead1`.
-/

public section

open Matrix Representation
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T V : Type*} [One T] [AddCommMonoid V] [Module ℂ V]
variable {G M I : T → Type*} [∀ t, Group (G t)] [∀ t, NormedAddCommGroup (M t)]
  [∀ t, InnerProductSpace ℂ (M t)] [∀ t, Fintype (I t)]
variable {J : ∀ t, Subgroup (G t)} (ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ (M t))
  (Γ : ∀ t, Subgroup (G t))
  [∀ t, Fintype (DoubleCoset.Quotient (Γ t : Set (G t)) (J t))]
  (c : ∀ t, DoubleCoset.Quotient (Γ t : Set (G t)) (J t) → G t)
  (hc : ∀ t q, DoubleCoset.mk (Γ t) (J t) (c t q) = q)
  (b : ∀ t, Module.Basis (I t) ℂ (M t)) (Q : ∀ t, Matrix (I t) (I t) ℤ)
  (hQ : ∀ t, (Q t).map (Int.castRingHom ℂ) = Matrix.gram ℂ (b t))
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms (Γ t)) (allowed : T → Nat.Primes → Prop)

/-- A twisted lattice for linear lifts to level forms with integral coefficient Gram matrices.
Use the ℓ² models of the targets, and test integrality on basis coordinates of the values at
the chosen representatives. The unweighted class-sum normalization gives the usual class
pairing at free levels with isometric coefficient actions. -/
noncomputable def ofLevelForms :
    TwistedLattice (fun t ↦ (ρ t).LevelFormsL2 (Γ t) (c t))
      (DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1) × I 1) V := by
  classical
  let C (t : T) := DoubleCoset.Quotient (Γ t : Set (G t)) (J t)
  let A (t : T) : Matrix (I t) (I t) ℚ := (Q t).map (Int.castRingHom ℚ)
  let B (t : T) : Matrix (C t × I t) (C t × I t) ℚ := (1 : Matrix _ _ ℚ) ⊗ₖ A t
  let e (t : T) : M t →ₗ[ℂ] (I t → ℂ) := (b t).equivFun.toLinearMap
  let ev (t : T) := (ρ t).levelFormsEquivL2 (Γ t) (c t) (hc t)
  have hA (t : T) : (A t).map (algebraMap ℚ ℂ) = Matrix.gram ℂ (b t) := by
    refine Eq.trans ?_ (hQ t)
    ext i j
    simp [A]
  have hGram (t : T) := (ρ t).levelForms_classSum_rationalGram (Γ t) (c t) (e t) (A t)
    (hA t ▸ Matrix.posDef_gram_of_linearIndependent (b t).linearIndependent)
    (fun x y ↦ by
      rw [hA t, Matrix.star_dotProduct_gram_mulVec]
      simp [e])
  refine ofIntegralGram (fun t ↦ (ev t).toLinearMap.comp (lift t)) allowed
    (fun t ↦ ((ρ t).levelFormsValueCoord (Γ t) (c t) (e t)).comp (ev t).symm.toLinearMap) B
    (hGram 1).1 (fun t x y ↦ ?_) (fun t ι _ i j ↦ ?_)
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ev, PiLp.inner_apply,
      Submodule.coe_inner, levelFormsEquivL2_symm_apply_representative, B] using
      (hGram t).2 ((ev t).symm x) ((ev t).symm y)
  · rcases i with ⟨q, i⟩
    rcases j with ⟨r, j⟩
    by_cases h : q = r <;> simp [B, A, h]

/-- Each lift is the original lift followed by evaluation in its ℓ² model. -/
@[simp] theorem ofLevelForms_lift (t : T) (x : V) :
    (ofLevelForms ρ Γ c hc b Q hQ lift allowed).lift t x =
      (ρ t).levelFormsEquivL2 (Γ t) (c t) (hc t) (lift t x) := by
  simp [ofLevelForms]

/-- The lattice uses the original rule for allowed twists. -/
@[simp] theorem ofLevelForms_allowed :
    (ofLevelForms ρ Γ c hc b Q hQ lift allowed).allowed = allowed := by
  simp [ofLevelForms]

/-- The distinguished coordinates are the basis coefficients of the distinguished values. -/
@[simp] theorem ofLevelForms_coord_apply (f : (ρ 1).LevelFormsL2 (Γ 1) (c 1))
    (q : DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1)) (i : I 1) :
    (ofLevelForms ρ Γ c hc b Q hQ lift allowed).coord f (q, i) = (b 1).equivFun (f q) i := by
  simp [ofLevelForms, levelFormsValueCoord_apply]

/-- The distinguished Gram matrix has one copy of the coefficient Gram matrix per class. -/
@[simp] theorem ofLevelForms_gram_apply
    (q r : DoubleCoset.Quotient (Γ 1 : Set (G 1)) (J 1)) (i j : I 1) [Decidable (q = r)] :
    (ofLevelForms ρ Γ c hc b Q hQ lift allowed).gram (q, i) (r, j) =
      if q = r then (Q 1 i j : ℚ) else 0 := by
  by_cases h : q = r <;> simp [ofLevelForms, h]

/-- At an allowed twist, an ℓ² tuple is integral exactly when all the basis coefficients of its
components are integral. -/
@[simp] theorem mem_integral_ofLevelForms_iff (t : T) (ι : PrimePadicIso)
    (f : (ρ t).LevelFormsL2 (Γ t) (c t))
    (ht : (ofLevelForms ρ Γ c hc b Q hQ lift allowed).allowed t ι.primeIndex) :
    f ∈ (ofLevelForms ρ Γ c hc b Q hQ lift allowed).integral t ι ht ↔
      ∀ q i, (b t).equivFun (f q) i ∈ ι.integers := by
  classical
  simp [ofLevelForms, Prod.forall, levelFormsValueCoord_apply]

end TauCeti.TwistedLattice
