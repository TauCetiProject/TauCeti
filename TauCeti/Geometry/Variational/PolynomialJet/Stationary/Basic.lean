/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.Geometry.Variational.PolynomialJet.Substitution
import TauCeti.Data.Finsupp.Multiset

/-!
# Stationary fields and differential ideals of jet polynomials

A field in a differential algebra is stationary for a polynomial jet density when
every Euler expression evaluates to zero along that field. The coordinate condition
on the derivations lets evaluation commute with prolongation, so its kernel is a
differential ideal. Such ideals are characterized by stability under formal transposes.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

variable {R ι α β B : Type*} [CommRing R] [Fintype ι] [CommSemiring B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B)

/-- The Euler equations for the density `L` hold at `f` in the differential algebra `B`.
The coordinates `x` and derivations `δ` determine the jet evaluation. -/
def IsStationary (L : PolynomialJet R ι α) : Prop :=
  ∀ a, fieldEval δ hδ x f (euler a L) = 0

theorem isStationary_iff (L : PolynomialJet R ι α) :
    IsStationary δ hδ x f L ↔ ∀ a, fieldEval δ hδ x f (euler a L) = 0 :=
  Iff.rfl

/-- A set stable under all total derivatives is stable under their iterates. -/
theorem mapsTo_iteratedTotalDeriv {S : Set (PolynomialJet R ι α)}
    (hS : ∀ i, Set.MapsTo (totalDeriv i) S S) (K : ι →₀ ℕ) :
    Set.MapsTo (iteratedTotalDeriv K) S S := by
  intro p hp
  induction K using Finsupp.induction_add_single_one with
  | zero => simpa using hp
  | add_single_one i K ih =>
    rw [iteratedTotalDeriv_add_single_one]
    exact hS i ih

/-- A jet ideal is differential exactly when all formal transposes in one fixed
field component preserve it. Testing just the first jets recovers the total derivatives. -/
theorem mapsTo_linearizationTranspose_iff (I : Ideal (PolynomialJet R ι α)) (a : α) :
    (∀ g, Set.MapsTo (linearizationTranspose g a) (I : Set (PolynomialJet R ι α)) I) ↔
      ∀ i, Set.MapsTo (totalDeriv i) (I : Set (PolynomialJet R ι α)) I := by
  constructor
  · intro h i p hp
    have ht := h (totalDeriv i (X (Sum.inr (a, 0)))) hp
    rw [linearizationTranspose_totalDeriv] at ht
    classical
    simpa using I.neg_mem ht
  · intro h g p hp
    rw [linearizationTranspose_apply]
    refine finsum_induction (fun q ↦ q ∈ I) I.zero_mem
      (fun _ _ hu hv ↦ I.add_mem hu hv) ?_
    intro K
    exact I.smul_of_tower_mem _ (mapsTo_iteratedTotalDeriv h K (I.mul_mem_left _ hp))

variable [DecidableEq ι]

/-- Substituting a differential expression and evaluating at `f` gives the jets of the
transformed field, including all derivatives of the coefficients of the substitution. -/
theorem fieldEval_substitution (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (ψ : β → PolynomialJet R ι α) (p : PolynomialJet R ι β) :
    fieldEval δ hδ x f (substitution ψ p) =
      fieldEval δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) p := by
  have h : (fieldEval δ hδ x f).comp (substitution ψ) =
      fieldEval δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) := by
    refine MvPolynomial.algHom_ext ?_
    rintro (j | ⟨b, K⟩)
    · simp
    · induction K using Finsupp.induction_add_single_one with
      | zero => simp
      | add_single_one i K ih =>
        rw [← totalDeriv_X_field, AlgHom.comp_apply, ← totalDeriv_substitution,
          ← apply_fieldEval _ _ _ _ i (fun j ↦ by by_cases e : i = j <;> simp [hx, e]),
          ← apply_fieldEval _ _ _ _ i (fun j ↦ by by_cases e : i = j <;> simp [hx, e])]
        exact congrArg (δ i) ih
  exact DFunLike.congr_fun h p

end TauCeti.PolynomialJet
