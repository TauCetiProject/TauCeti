/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.GroupTheory.DoubleCoset.Mass
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Reciprocal stabilizer weights on orbits

In a count of orbits by height, an orbit with stabilizer of order `r` contributes `1/r`
to the mass. We use `TauCeti.cardStabilizerOnOrbit` to assign this real weight without
choosing representatives. This is the summand of `TauCeti.orbitMass` viewed in the reals.

The normalization matters for actions with a kernel. Removing a finite kernel multiplies
each weight by its order. More generally, a finite subgroup fixing a point gives a
normalization by the number of its cosets in the stabilizer, even without normality.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §2.1.
-/

public section

open TauCeti

namespace MulAction.orbitRel.Quotient

variable {G V : Type*} [Group G] [MulAction G V]

/-- For a finite acting group, the orbit projection has finite fibres.
This permits pulling back a Northcott height to representatives. -/
instance instTendstoCofiniteMk [Finite G] :
    Filter.TendstoCofinite (Quotient.mk (orbitRel G V)) := by
  rw [Filter.tendstoCofinite_iff_finite_preimage_singleton]
  intro (q : orbitRel.Quotient G V)
  have h : Quotient.mk (orbitRel G V) ⁻¹' {q} = q.orbit := by
    ext v
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_orbit]
  rw [h, orbit_eq_orbit_out q Quotient.out_eq']
  exact Finite.finite_mulAction_orbit _

/-- The reciprocal of the order of the stabilizer of an orbit representative.
An infinite stabilizer has weight zero. -/
noncomputable def stabilizerWeight (q : orbitRel.Quotient G V) : ℝ :=
  (cardStabilizerOnOrbit q : ℝ)⁻¹

theorem stabilizerWeight_def (q : orbitRel.Quotient G V) :
    q.stabilizerWeight = (cardStabilizerOnOrbit q : ℝ)⁻¹ :=
  (rfl)

/-- Evaluate the weight at a representative of the orbit. -/
@[simp] theorem stabilizerWeight_mk (v : V) :
    stabilizerWeight (⟦v⟧ : orbitRel.Quotient G V) = (Nat.card (stabilizer G v) : ℝ)⁻¹ := by
  rw [stabilizerWeight_def, cardStabilizerOnOrbit_mk]

/-- Stabilizer weights are nonnegative, including at infinite stabilizers. -/
theorem stabilizerWeight_nonneg (q : orbitRel.Quotient G V) : 0 ≤ q.stabilizerWeight :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Positive weight detects precisely the finite stabilizers. -/
theorem stabilizerWeight_pos_iff (v : V) :
    0 < stabilizerWeight (⟦v⟧ : orbitRel.Quotient G V) ↔ Finite (stabilizer G v) := by
  rw [stabilizerWeight_mk, inv_pos, Nat.cast_pos, Nat.card_pos_iff]
  exact and_iff_right inferInstance

/-- An orbit has weight one exactly when its stabilizer has order one. -/
@[simp] theorem stabilizerWeight_eq_one_iff (q : orbitRel.Quotient G V) :
    q.stabilizerWeight = 1 ↔ cardStabilizerOnOrbit q = 1 := by
  rw [stabilizerWeight_def, inv_eq_one, Nat.cast_eq_one]

/-- The full unit weight occurs precisely at trivial stabilizers. -/
theorem stabilizerWeight_mk_eq_one_iff (v : V) :
    stabilizerWeight (⟦v⟧ : orbitRel.Quotient G V) = 1 ↔ stabilizer G v = ⊥ := by
  rw [stabilizerWeight_eq_one_iff, cardStabilizerOnOrbit_mk, Subgroup.card_eq_one]

/-- An orbit with nontrivial stabilizer contributes at most half a unit of mass. -/
theorem stabilizerWeight_le_half {q : orbitRel.Quotient G V}
    (h : cardStabilizerOnOrbit q ≠ 1) : q.stabilizerWeight ≤ 1 / 2 := by
  rw [stabilizerWeight_def, one_div]
  by_cases hz : cardStabilizerOnOrbit q = 0
  · simp [hz]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.two_le_iff _).mpr ⟨hz, h⟩)

/-- Each orbit contributes at most one to the mass. -/
theorem stabilizerWeight_le_one (q : orbitRel.Quotient G V) : q.stabilizerWeight ≤ 1 := by
  rw [stabilizerWeight_def]
  exact Nat.cast_inv_le_one _

/-- For a finite subgroup fixing `v`, multiplying the orbit weight by the subgroup order
gives the reciprocal of its index in the stabilizer. -/
theorem natCard_mul_stabilizerWeight (v : V) {Z : Subgroup G} [Finite Z]
    (hZ : Z ≤ stabilizer G v) :
    Nat.card Z * stabilizerWeight (⟦v⟧ : orbitRel.Quotient G V) =
      (Z.relIndex (stabilizer G v) : ℝ)⁻¹ := by
  have h := Subgroup.relIndex_mul_card (H := Z) (K := stabilizer G v)
  rw [inf_eq_left.mpr hZ] at h
  have hpos : (Nat.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [stabilizerWeight_mk, ← h, Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ hpos]

/-- Passing through a surjection of acting groups scales the weight by the order of
its finite kernel. Compatibility of the two actions is needed only at `v`. -/
theorem natCard_ker_mul_stabilizerWeight {H : Type*} [Group H] [MulAction H V]
    (φ : G →* H) (hφ : Function.Surjective φ) [Finite φ.ker] (v : V)
    (h : ∀ g : G, φ g • v = g • v) :
    Nat.card φ.ker * stabilizerWeight (⟦v⟧ : orbitRel.Quotient G V) =
      stabilizerWeight (⟦v⟧ : orbitRel.Quotient H V) := by
  have hpos : (Nat.card φ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [stabilizerWeight_mk, stabilizerWeight_mk,
    card_stabilizer_eq_card_ker_mul_card_stabilizer φ hφ v h, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ hpos]

/-- For a finite group, the weight times the group order is the orbit size. -/
theorem natCard_mul_stabilizerWeight_eq_natCard_orbit [Finite G]
    (q : orbitRel.Quotient G V) : Nat.card G * q.stabilizerWeight = Nat.card q.orbit := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hpos : (Nat.card (stabilizer G v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [orbit_mk, stabilizerWeight_mk, ← (stabilizer G v).index_mul_card, index_stabilizer,
      Nat.card_coe_set_eq, Nat.cast_mul, mul_inv_cancel_right₀ hpos]

/-- Summing the real weights agrees with the rational orbit mass, also for infinite groups. -/
theorem finsum_stabilizerWeight_eq_orbitMass (G V : Type*) [Group G] [MulAction G V] :
    ∑ᶠ q : orbitRel.Quotient G V, q.stabilizerWeight = (orbitMass G V : ℝ) := by
  rw [orbitMass_def]
  symm
  refine ((Rat.castHom ℝ).toAddMonoidHom.map_finsum_of_injective Rat.cast_injective _).trans ?_
  simp [stabilizerWeight_def]

/-- The total mass of a finite group action is the size of the space divided by
the group order. For an infinite space both sides are zero by convention. -/
theorem finsum_stabilizerWeight (G V : Type*) [Group G] [MulAction G V] [Finite G] :
    ∑ᶠ q : orbitRel.Quotient G V, q.stabilizerWeight = (Nat.card V : ℝ) / Nat.card G := by
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [finsum_stabilizerWeight_eq_orbitMass, eq_div_iff hG, mul_comm]
  exact_mod_cast natCard_mul_orbitMass (G := G) (α := V)

end MulAction.orbitRel.Quotient
