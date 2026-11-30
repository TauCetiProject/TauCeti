/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.InnerProduct

/-!
# Twisted lattices with level-form targets

When the targets of the lifts are level forms with unweighted class-sum pairings, local
integrality of the coefficient Gram matrix suffices to build a twisted lattice. Its local
tests are the coefficient coordinates at the class representatives; its conjugate norms
use the block diagonal Gram matrix of the untwisted target. To test a source vector, use
`TwistedLattice.mem_integralVectors_iff` followed by `mem_integral_ofLevelForms_iff`.

The normalization is that of `New.Data.targetLattice` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/IntegralTargetForms.lean).
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T G M V k : Type*} [One T] [Group G] [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [AddCommMonoid V] [Module ℂ V] [Fintype k] {J : T → Subgroup G}
  (Γ : Subgroup G) (ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ M)

variable [∀ t, Fintype (DoubleCoset.Quotient (Γ : Set G) (J t))]
  [∀ t, DecidableEq (DoubleCoset.Quotient (Γ : Set G) (J t))]
  (c : ∀ t, DoubleCoset.Quotient (Γ : Set G) (J t) → G)
  (hc : ∀ t q, DoubleCoset.mk Γ (J t) (c t q) = q)
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms Γ) (allowed : T → Nat.Primes → Prop)
  (e : M →ₗ[ℂ] (k → ℂ)) (Q : Matrix k k ℚ)
  (hpos : (Q.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : M, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
  (hQ : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
    ∀ i j, algebraMap ℚ ℂ (Q i j) ∈ ι.integers)

/-- Assemble a twisted lattice from lifts into level forms with the unweighted class-sum
inner product. This is the class-sum product for trivial stabilizers. The levels and
coefficient actions can depend on the twist, while the coefficient coordinates and Gram
matrix are common to all twists. -/
noncomputable def ofLevelForms :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    TwistedLattice (fun t ↦ ↥((ρ t).levelForms Γ))
      (DoubleCoset.Quotient (Γ : Set G) (J 1) × k) V :=
  letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
  letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
  let C (t : T) := DoubleCoset.Quotient (Γ : Set G) (J t)
  ofIntegralGram lift allowed (fun t ↦ (ρ t).levelFormsValueCoord Γ (c t) e)
    (fun t ↦ (1 : Matrix (C t) (C t) ℚ) ⊗ₖ Q)
    ((ρ 1).levelForms_classSum_rationalGram Γ (c 1) e Q hpos hinner).1
    (fun t f g ↦ ((ρ t).levelFormsClassSum_inner Γ (c t) (hc t) f g).trans
      (((ρ t).levelForms_classSum_rationalGram Γ (c t) e Q hpos hinner).2 f g))
    (fun t ι ht i j ↦ by
      by_cases hij : i.1 = j.1
      · simpa [Matrix.kronecker_apply, Matrix.one_apply, hij] using hQ t ι ht i.2 j.2
      · simp [hij])

/-- The lattice uses the original lift maps. -/
@[simp] theorem ofLevelForms_lift :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).lift = lift := by
  simp only [ofLevelForms, ofIntegralGram_lift]

/-- The lattice uses the given condition on twists at each prime. -/
@[simp] theorem ofLevelForms_allowed :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).allowed = allowed := by
  simp only [ofLevelForms, ofIntegralGram_allowed]

/-- The distinguished coordinates are those of the untwisted level form. -/
@[simp] theorem ofLevelForms_coord :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).coord =
      (ρ 1).levelFormsValueCoord Γ (c 1) e := by
  simp only [ofLevelForms, ofIntegralGram_coord]

/-- The Gram matrix is the coefficient Gram matrix repeated once per untwisted class. -/
@[simp] theorem ofLevelForms_gram :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).gram =
      (1 : Matrix (DoubleCoset.Quotient (Γ : Set G) (J 1))
        (DoubleCoset.Quotient (Γ : Set G) (J 1)) ℚ) ⊗ₖ Q := by
  simp only [ofLevelForms, ofIntegralGram_gram]

/-- Integrality in the twist target is equivalent to integrality of every coefficient at
each chosen representative. -/
@[simp] theorem mem_integral_ofLevelForms_iff (t : T) (ι : PrimePadicIso)
    {f : (ρ t).levelForms Γ} :
    letI (t : T) := (ρ t).levelFormsClassSumNormedAddCommGroup Γ (c t) (hc t)
    letI (t : T) := (ρ t).levelFormsClassSumInnerProductSpace Γ (c t) (hc t)
    ∀ ht, f ∈ (ofLevelForms Γ ρ c hc lift allowed e Q hpos hinner hQ).integral t ι ht ↔
      ∀ q i, e ((f : G → M) (c t q)) i ∈ ι.integers := by
  intro ht
  simp only [ofLevelForms, mem_integral_ofIntegralGram_iff, Prod.forall,
    Representation.levelFormsValueCoord_apply]

end TauCeti.TwistedLattice
