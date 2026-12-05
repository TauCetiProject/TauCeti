/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.L2
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Twisted lattices from class sums of level forms

For each twist, evaluate the output of the lift at double coset representatives. Use the `ℓ²`
product of stabilizer invariants for the twisted target. The class-sum Gram matrix has one copy
of the coefficient Gram matrix per class, so integrality of the coefficient Gram entries at
an allowed prime suffices for the mixed pairing at conjugate prime-adic embeddings.

The unweighted pairing is the class-sum pairing at free levels, as used by
`New.Data.targetLattice` in [grh-lean, `New/Reduction/IntegralTargetForms.lean`][short-proof].
We use `Representation.levelFormsEquivPi` and `TwistedLattice.ofIntegralGram` to assemble it.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean
-/

public section

open Matrix Representation
open scoped InnerProductSpace ComplexOrder Kronecker

namespace TauCeti.TwistedLattice

variable {T V G : Type*} [One T] [Group G] [AddCommMonoid V] [Module ℂ V]
  {J : T → Subgroup G} {M I : T → Type*} [∀ t, NormedAddCommGroup (M t)]
  [∀ t, InnerProductSpace ℂ (M t)] [∀ t, Fintype (I t)]
  (Γ : Subgroup G)

variable [∀ t, Fintype (DoubleCoset.Quotient (Γ : Set G) (J t))]
  [∀ t, DecidableEq (DoubleCoset.Quotient (Γ : Set G) (J t))]
  (ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ (M t))
  (c : ∀ t, DoubleCoset.Quotient (Γ : Set G) (J t) → G)
  (hc : ∀ t q, DoubleCoset.mk Γ (J t) (c t q) = q)
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms Γ) (allowed : T → Nat.Primes → Prop)
  (e : ∀ t, M t →ₗ[ℂ] (I t → ℂ)) (Q : ∀ t, Matrix (I t) (I t) ℚ)
  (hpos : ((Q 1).map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ t (x y : M t), ⟪x, y⟫_ℂ = star (e t x) ⬝ᵥ ((Q t).map (algebraMap ℚ ℂ) *ᵥ e t y))
  (hQ : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
    ∀ i j, algebraMap ℚ ℂ (Q t i j) ∈ ι.integers)

/-- Construct the twisted lattice of unweighted class sums of level forms. The local integrality
condition is imposed on the entries of the coefficient Gram matrices, not on matrices indexed
by all the classes. Positivity on the full coefficient coordinate space is required only for
the distinguished twist. -/
noncomputable def ofLevelForms :
    TwistedLattice (fun t ↦ (ρ t).levelFormsL2 Γ (c t))
      (DoubleCoset.Quotient (Γ : Set G) (J 1) × I 1) V := by
  let C (t : T) := DoubleCoset.Quotient (Γ : Set G) (J t)
  letI (t : T) : Fintype (C t × I t) := inferInstanceAs (Fintype (_ × _))
  letI (t : T) : DecidableEq (C t) := inferInstanceAs (DecidableEq (DoubleCoset.Quotient _ _))
  refine ofIntegralGram (C := fun t ↦ C t × I t)
    (fun t ↦ ((ρ t).levelFormsEquivL2 Γ (c t) (hc t)).toLinearMap.comp (lift t)) allowed
    (fun t ↦ ((ρ t).levelFormsValueCoord Γ (c t) (e t)).comp
      ((ρ t).levelFormsEquivL2 Γ (c t) (hc t)).symm.toLinearMap)
    (fun t ↦ (1 : Matrix (C t) (C t) ℚ) ⊗ₖ Q t)
    (by
      rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
      exact hpos.one_kronecker) ?_ ?_
  · intro t x y
    obtain ⟨f, rfl⟩ := ((ρ t).levelFormsEquivL2 Γ (c t) (hc t)).surjective x
    obtain ⟨g, rfl⟩ := ((ρ t).levelFormsEquivL2 Γ (c t) (hc t)).surjective y
    simpa only [inner_levelFormsEquivL2, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using
      (ρ t).levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
        Γ (c t) (e t) (Q t) (hinner t) f g
  · rintro t ι ht ⟨q, i⟩ ⟨r, j⟩
    by_cases h : q = r
    · simpa only [Matrix.kronecker_apply, Matrix.one_apply, ite_eq_left h, one_mul] using
        hQ t ι ht i j
    · simp [h]

/-- The lift is the given level-form lift followed by passage to the `ℓ²` model. -/
@[simp] theorem ofLevelForms_lift (t : T) (v : V) :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).lift t v =
      (ρ t).levelFormsEquivL2 Γ (c t) (hc t) (lift t v) := by
  simp only [ofLevelForms, ofIntegralGram_lift, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- Passing to the `ℓ²` model neither gains nor loses injectivity at any twist. -/
@[simp] theorem ofLevelForms_lift_injective_iff (t : T) :
    Function.Injective ((ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).lift t) ↔
      Function.Injective (lift t) := by
  simpa only [Function.Injective, Function.comp_def, LinearEquiv.coe_toEquiv, ofLevelForms_lift]
    using Equiv.comp_injective (lift t) ((ρ t).levelFormsEquivL2 Γ (c t) (hc t)).toEquiv

/-- The allowed twists are unchanged. -/
@[simp] theorem ofLevelForms_allowed :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).allowed = allowed := by
  simp only [ofLevelForms, ofIntegralGram_allowed]

/-- The distinguished Gram matrix repeats the coefficient block once per class. -/
@[simp] theorem ofLevelForms_gram :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).gram =
      (1 : Matrix (DoubleCoset.Quotient (Γ : Set G) (J 1)) _ ℚ) ⊗ₖ Q 1 := by
  simp only [ofLevelForms, ofIntegralGram_gram]

/-- The distinguished coordinates are the coefficients of the tuple in the `ℓ²` model. -/
@[simp] theorem ofLevelForms_coord_apply (z : (ρ 1).levelFormsL2 Γ (c 1))
    (q : DoubleCoset.Quotient (Γ : Set G) (J 1)) (i : I 1) :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).coord z (q, i) = e 1 (z.ofLp q) i := by
  simp only [ofLevelForms, ofIntegralGram_coord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    levelFormsValueCoord_apply, levelFormsEquivL2_symm_apply_rep]

/-- A tuple in an allowed twist is integral exactly when its coordinates at each class are. -/
@[simp] theorem mem_integral_ofLevelForms_iff (t : T) (ι : PrimePadicIso)
    (ht : (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).allowed t ι.primeIndex)
    {z : (ρ t).levelFormsL2 Γ (c t)} :
    z ∈ (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).integral t ι ht ↔
      ∀ q i, e t (z.ofLp q) i ∈ ι.integers := by
  -- The submodule depends on `ht`, so unfold the constructor in its type as well.
  unfold ofLevelForms at ht ⊢
  simp only [mem_integral_ofIntegralGram_iff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Prod.forall, levelFormsValueCoord_apply, levelFormsEquivL2_symm_apply_rep]

end TauCeti.TwistedLattice
