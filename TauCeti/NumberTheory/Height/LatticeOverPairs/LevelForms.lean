/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.InnerProduct
import TauCeti.LinearAlgebra.Matrix.Kronecker.Map
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Twisted lattices from class sums of level forms

Suppose a family of linear lifts takes values in spaces of level forms. In class-value
coordinates, the unweighted class sum has one copy of the coefficient Gram matrix at
each double coset. If the coefficient Gram entries are integral at the allowed embeddings,
classwise integrality therefore defines a twisted lattice. At a free level this uses the
class-sum pairing with no stabilizer denominators.

This construction realizes the class-sum part of `New.Data.targetLattice` in
`New/Reduction/IntegralTargetForms.lean` in the `grh/src` directory of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T G V : Type*} [One T] [Group G] [AddCommMonoid V] [Module ℂ V]
  {J : T → Subgroup G} {M I : T → Type*} [∀ t, NormedAddCommGroup (M t)]
  [∀ t, InnerProductSpace ℂ (M t)] [∀ t, Fintype (I t)]
  (Γ : Subgroup G) (ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ (M t))
  [∀ t, Fintype (DoubleCoset.Quotient (Γ : Set G) (J t))]
  [∀ t, DecidableEq (DoubleCoset.Quotient (Γ : Set G) (J t))]
  (c : ∀ t, DoubleCoset.Quotient (Γ : Set G) (J t) → G)
  (hc : ∀ t q, DoubleCoset.mk Γ (J t) (c t q) = q)
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms Γ) (allowed : T → Nat.Primes → Prop)
  (e : ∀ t, M t →ₗ[ℂ] (I t → ℂ)) (Q : ∀ t, Matrix (I t) (I t) ℚ)
  (hpos : ((Q 1).map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ t (x y : M t),
    ⟪x, y⟫_ℂ = star (e t x) ⬝ᵥ ((Q t).map (algebraMap ℚ ℂ) *ᵥ e t y))
  (hQ : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
    ∀ i j, algebraMap ℚ ℂ (Q t i j) ∈ ι.integers)

/-- The coefficient coordinates of each component of a product of fixed value spaces. -/
private def classCoordinates (t : T) :
    (ρ t).LevelFormsPiLp Γ (c t) →ₗ[ℂ] (DoubleCoset.Quotient (Γ : Set G) (J t) × I t → ℂ) :=
  { toFun := fun x i ↦ e t (x i.1 : M t) i.2
    map_add' := fun x y ↦ by ext i; simp
    map_smul' := fun a x ↦ by ext i; simp }

omit [One T] in
include hinner in
/-- The unweighted Gram pairing on the product is the sum of the coefficient pairings. -/
private theorem inner_eq_classCoordinates (t : T) (x y : (ρ t).LevelFormsPiLp Γ (c t)) :
    ⟪x, y⟫_ℂ = star (classCoordinates Γ ρ c e t x) ⬝ᵥ
      (((1 : Matrix _ _ ℂ) ⊗ₖ (Q t).map (algebraMap ℚ ℂ)) *ᵥ
        classCoordinates Γ ρ c e t y) := by
  rw [PiLp.inner_apply, Matrix.star_dotProduct_one_kronecker_mulVec]
  exact Finset.sum_congr rfl fun q _ ↦ hinner t (x q : M t) (y q : M t)

include hc lift allowed e hpos hinner hQ in
/-- The twisted lattice of a family of level-form lifts with the unweighted class sum at
 each twist. It tests the coordinates of each lift at the representatives for that twist. -/
noncomputable def ofLevelForms :
    TwistedLattice (fun t ↦ (ρ t).LevelFormsPiLp Γ (c t))
      (DoubleCoset.Quotient (Γ : Set G) (J 1) × I 1) V := by
  refine ofIntegralGram
    (fun t ↦ ((ρ t).levelFormsEquivPiLp Γ (c t) (hc t)).toLinearMap.comp (lift t)) allowed
    (classCoordinates Γ ρ c e) (fun t ↦ (1 : Matrix _ _ ℚ) ⊗ₖ Q t)
    (by
      rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
      exact hpos.one_kronecker)
    (fun t x y ↦ ?_) (fun t ι ht i j ↦ ?_)
  · rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
    exact inner_eq_classCoordinates Γ ρ c e Q hinner t x y
  · obtain ⟨q, i⟩ := i
    obtain ⟨r, j⟩ := j
    by_cases h : q = r
    · simpa [Matrix.one_apply, h] using hQ t ι ht i j
    · simp [h]

/-- In the class-sum realization, each component of a lift is its value at the corresponding
representative. -/
@[simp] theorem coe_ofLevelForms_lift_apply (t : T) (v : V)
    (q : DoubleCoset.Quotient (Γ : Set G) (J t)) :
    ((ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).lift t v q : M t) =
      (lift t v : G → M t) (c t q) := by
  simp only [ofLevelForms, ofIntegralGram_lift, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Representation.coe_levelFormsEquivPiLp_apply]

/-- The rule specifying which twists are allowed is unchanged by the class-sum realization. -/
@[simp] theorem ofLevelForms_allowed :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).allowed = allowed := by
  simp only [ofLevelForms, ofIntegralGram_allowed]

/-- A source vector is integral at an embedding exactly when every coefficient of its lift
at every class representative is integral for all twists allowed at that prime. -/
theorem mem_integralVectors_ofLevelForms_iff (ι : PrimePadicIso) (v : V) :
    v ∈ (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).integralVectors ι ↔
      ∀ t, allowed t ι.primeIndex → ∀ q i, e t ((lift t v : G → M t) (c t q)) i ∈ ι.integers := by
  simp only [mem_integralVectors_iff, ofLevelForms, ofIntegralGram_allowed,
    mem_integral_ofIntegralGram_iff, ofIntegralGram_lift, LinearMap.comp_apply]
  simp only [classCoordinates, LinearMap.coe_mk, AddHom.coe_mk, Prod.forall,
    LinearEquiv.coe_coe, Representation.coe_levelFormsEquivPiLp_apply]

/-- An injective lift stays injective after evaluation in class coordinates. -/
theorem injective_ofLevelForms_lift (t : T) (ht : Function.Injective (lift t)) :
    Function.Injective ((ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).lift t) := by
  simpa only [ofLevelForms, ofIntegralGram_lift, LinearMap.coe_comp, LinearEquiv.coe_coe] using
    ((ρ t).levelFormsEquivPiLp Γ (c t) (hc t)).injective.comp ht

/-- A distinguished-target coordinate is the corresponding coefficient of the class value. -/
@[simp] theorem ofLevelForms_coord_apply (x : (ρ 1).LevelFormsPiLp Γ (c 1))
    (q : DoubleCoset.Quotient (Γ : Set G) (J 1)) (i : I 1) :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).coord x (q, i) = e 1 (x q : M 1) i := by
  simp only [ofLevelForms, ofIntegralGram_coord, classCoordinates, LinearMap.coe_mk, AddHom.coe_mk]

/-- The distinguished Gram matrix has one coefficient Gram block per double coset. -/
theorem ofLevelForms_gram :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).gram =
      (1 : Matrix _ _ ℚ) ⊗ₖ Q 1 := by
  simp only [ofLevelForms, ofIntegralGram_gram]

/-- The conjugated squared norm is the sum of the coefficient squared norms calculated
with the conjugated coordinates at each class. -/
theorem normSqAt_ofLevelForms (σ : ℂ ≃+* ℂ) (v : V) :
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).normSqAt σ v =
      ∑ q, let w := fun i ↦ σ (e 1 ((lift 1 v : G → M 1) (c 1 q)) i)
           (star w ⬝ᵥ ((Q 1).map (algebraMap ℚ ℂ) *ᵥ w)).re := by
  rw [normSqAt_def, ofLevelForms_gram, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.star_dotProduct_one_kronecker_mulVec]
  simp only [Complex.re_sum, ofLevelForms_coord_apply, coe_ofLevelForms_lift_apply]

end TauCeti.TwistedLattice
