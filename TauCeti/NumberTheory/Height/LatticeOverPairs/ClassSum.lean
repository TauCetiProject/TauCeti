/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.RepresentationTheory.LevelForms.Free
public import TauCeti.RepresentationTheory.LevelForms.ClassSum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Twisted lattices of free level forms

Given lifts into level forms with trivial class stabilizers, realize each target by its
values at class representatives, with the finite `L²` product. The coefficient Gram matrix
repeats once per class, so there are no stabilizer denominators in the integrality test.
Only the distinguished lift is used to measure sizes at complex automorphisms.
The membership simp lemmas, together with `TwistedLattice.mem_integralVectors_iff`,
test integrality on the coefficients of the allowed lifts.

This realizes the class-sum construction of `New.Data.targetLattice` in lsernau/grh-lean,
`grh/src/New/Reduction/IntegralTargetForms.lean` at revision `72fead1`, using
`Representation.levelFormsEquivPi` and `TwistedLattice.ofIntegralGram`.
-/

public section

open Matrix MulOpposite
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.TwistedLattice

variable {T G : Type*} [Group G] {Γ : Subgroup G} {J : T → Subgroup G} {M I : T → Type*}
  [∀ t, NormedAddCommGroup (M t)] [∀ t, InnerProductSpace ℂ (M t)]
  (e : ∀ t, M t →ₗ[ℂ] (I t → ℂ))

/-- The coefficient coordinates on the individual class values. -/
private def classSumCoord (t : T) :
    PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t) →ₗ[ℂ]
      (DoubleCoset.Quotient (Γ : Set G) (J t) × I t → ℂ) :=
  LinearMap.pi fun i ↦ (LinearMap.proj i.2).comp ((e t).comp
    ((LinearMap.proj (φ := fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t) i.1).comp
      (WithLp.linearEquiv 2 ℂ (DoubleCoset.Quotient (Γ : Set G) (J t) → M t)).toLinearMap))

private theorem classSumCoord_apply (t : T)
    (v : PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t))
    (q : DoubleCoset.Quotient (Γ : Set G) (J t)) (i : I t) :
    classSumCoord e t v (q, i) = e t (v q) i := (rfl)

variable [One T] {V : Type*} [AddCommMonoid V] [Module ℂ V]
  [∀ t, Fintype (DoubleCoset.Quotient (Γ : Set G) (J t))] [∀ t, Fintype (I t)]
  {ρ : ∀ t, Representation ℂ (J t)ᵐᵒᵖ (M t)}
  (lift : ∀ t, V →ₗ[ℂ] (ρ t).levelForms Γ) (allowed : T → Nat.Primes → Prop)
  (c : ∀ t, DoubleCoset.Quotient (Γ : Set G) (J t) → G)
  (hc : ∀ t q, DoubleCoset.mk Γ (J t) (c t q) = q)
  (hfree : ∀ t q, mackeySubgroup (c t q) (J t) Γ = ⊥)
  (Q : ∀ t, Matrix (I t) (I t) ℚ) (hpos : ((Q 1).map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ t (x y : M t), ⟪x, y⟫_ℂ = star (e t x) ⬝ᵥ ((Q t).map (algebraMap ℚ ℂ) *ᵥ e t y))
  (hQ : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
    ∀ i j, algebraMap ℚ ℂ (Q t i j) ∈ ι.integers)

/-- Assemble a twisted lattice from lifts into free level forms. The value space of each
level carries its class-sum metric, with one copy of the coefficient metric per class.
The coefficient Gram entries need only be integral at the primes allowing that twist. -/
noncomputable def ofClassSum : TwistedLattice
    (fun t ↦ PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t))
    (DoubleCoset.Quotient (Γ : Set G) (J 1) × I 1) V := by
  classical
  refine ofIntegralGram (S := fun t ↦ PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t))
    (fun t ↦ (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
      (((ρ t).levelFormsEquivFunOfFree Γ (c t) (hc t) (hfree t)).toLinearMap.comp (lift t)))
    allowed (classSumCoord e)
    (fun t ↦ (1 : Matrix (DoubleCoset.Quotient (Γ : Set G) (J t)) _ ℚ) ⊗ₖ Q t) ?_ ?_ ?_
  · rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
    exact hpos.one_kronecker
  · intro t x y
    rw [PiLp.inner_apply, Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.dotProduct_one_kronecker_mulVec]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [hinner t (x q) (y q)]
      congr 1
  · rintro t ι ht ⟨q, i⟩ ⟨r, j⟩
    by_cases h : q = r
    · simpa only [Matrix.kronecker_apply, Matrix.one_apply, ite_eq_left h, one_mul]
        using hQ t ι ht i j
    · simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_eq_right h, zero_mul, map_zero,
        zero_mem]

/-- The allowed twists are unchanged. -/
@[simp] theorem ofClassSum_allowed :
    (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).allowed = allowed := by
  simp [ofClassSum]

/-- The lifted tuple at a class is the value of the original lift at its representative. -/
@[simp] theorem ofClassSum_lift_apply (t : T) (v : V) (q : DoubleCoset.Quotient (Γ : Set G) (J t)) :
    (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).lift t v q =
      (lift t v : G → M t) (c t q) := by
  simp [ofClassSum]

/-- Passing to class values does not change whether a lift is injective. -/
theorem ofClassSum_lift_injective_iff (t : T) :
    Function.Injective ((ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).lift t) ↔
      Function.Injective (lift t) := by
  constructor
  · intro hinj v w hvw
    apply hinj
    ext q
    simp only [ofClassSum_lift_apply, hvw]
  · intro hinj v w hvw
    apply hinj
    refine (ρ t).levelForms_ext (c t) (hc t) fun q ↦ ?_
    simpa only [ofClassSum_lift_apply] using congrArg (fun z ↦ z q) hvw

/-- The archimedean coordinates are the coefficient coordinates of the distinguished tuple. -/
@[simp] theorem ofClassSum_coord_apply
    (v : PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J 1) ↦ M 1))
    (q : DoubleCoset.Quotient (Γ : Set G) (J 1)) (i : I 1) :
    (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).coord v (q, i) = e 1 (v q) i := by
  simp [ofClassSum, classSumCoord_apply]

/-- The archimedean Gram matrix repeats the distinguished coefficient matrix along the diagonal. -/
theorem ofClassSum_gram [DecidableEq (DoubleCoset.Quotient (Γ : Set G) (J 1))] :
    (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).gram =
      (1 : Matrix (DoubleCoset.Quotient (Γ : Set G) (J 1)) _ ℚ) ⊗ₖ Q 1 := by
  rw [ofClassSum, ofIntegralGram_gram]
  -- The identity matrix is independent of the choice of decidable equality.
  congr
  exact Subsingleton.elim _ _

/-- A tuple at an allowed twist is integral exactly when its coordinates are integral in
all classes. -/
@[simp] theorem mem_integral_ofClassSum_iff (t : T) (ι : PrimePadicIso)
    (ht : (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).allowed t ι.primeIndex)
    {v : PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) (J t) ↦ M t)} :
    v ∈ (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).integral t ι ht ↔
      ∀ q i, e t (v q) i ∈ ι.integers := by
  simp [ofClassSum, classSumCoord_apply, Prod.forall]

/-- At each complex automorphism the squared norm sums the coefficient Gram norms of the
conjugated values of the distinguished lift, with weight one at each class. -/
theorem normSqAt_ofClassSum (σ : ℂ ≃+* ℂ) (v : V) :
    (ofClassSum e lift allowed c hc hfree Q hpos hinner hQ).normSqAt σ v =
      ∑ q : DoubleCoset.Quotient (Γ : Set G) (J 1),
        let z : I 1 → ℂ := fun i ↦ σ (e 1 ((lift 1 v : G → M 1) (c 1 q)) i)
        (star z ⬝ᵥ ((Q 1).map (algebraMap ℚ ℂ) *ᵥ z)).re := by
  classical
  rw [TwistedLattice.normSqAt_def, ofClassSum_gram, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.dotProduct_one_kronecker_mulVec,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_apply, ofClassSum_coord_apply, ofClassSum_lift_apply]
  rfl

/-- For a unitary coefficient action the pairing of the lifted tuples is the canonical
double-coset class sum, not a pairing depending on which representatives were chosen. -/
theorem inner_lift_ofClassSum (t : T)
    (hρ : ∀ u x y, ⟪ρ t (op u) x, ρ t (op u) y⟫_ℂ = ⟪x, y⟫_ℂ) (v w : V) :
    let L := ofClassSum e lift allowed c hc hfree Q hpos hinner hQ
    ⟪L.lift t v, L.lift t w⟫_ℂ = doubleCosetClassSum Γ (J t)
      (fun a ↦ ⟪(lift t v : G → M t) a, (lift t w : G → M t) a⟫_ℂ) := by
  classical
  dsimp only
  rw [PiLp.inner_apply]
  simp only [ofClassSum_lift_apply]
  have hcard (q : DoubleCoset.Quotient (Γ : Set G) (J t)) :
      Nat.card (mackeySubgroup (c t q) (J t) Γ) = 1 := by
    rw [hfree t q, Subgroup.card_bot]
  rw [(ρ t).doubleCosetClassSum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec Γ
    (c t) (hc t) hcard hρ (e t) (Q t) (hinner t) (lift t v) (lift t w)]
  exact (ρ t).levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
    Γ (c t) (e t) (Q t) (hinner t) (lift t v) (lift t w)

end TauCeti.TwistedLattice
