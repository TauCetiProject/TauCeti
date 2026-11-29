/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Indices of nonzero-vector stabilizers

Over a finite field of size `q` the point stabilizer of a nonzero vector in `GLᵣ` has
index `q^r - 1`. Under a surjective simultaneous reduction these indices multiply,
even when the residue fields differ. The index supplies the factor relating the Haar
volumes of a compact group of integral isometries and its open subgroup imposing the
vector conditions at split places.

The split-place index calculation is `New.Filling.index_comap_vectorFixer` in
`grh/src/New/Spanning/Frames/FixedLines.lean` of <https://github.com/lsernau/grh-lean>
(revision `72fead1`).
-/

public section

open Matrix MulAction

namespace Matrix.GeneralLinearGroup

/-- The index of a nonzero-vector stabilizer is the number of nonzero vectors. For an infinite
orbit both sides are zero by the convention for `Subgroup.index` and `Nat.card`. -/
theorem index_stabilizer_of_ne_zero {n D : Type*} [Fintype n] [DecidableEq n] [DivisionRing D]
    {v : n → D} (hv : v ≠ 0) :
    (stabilizer (GL n D) v).index = Nat.card D ^ Nat.card n - 1 := by
  let v' : TauCeti.nonzeroVectors n D := ⟨v, TauCeti.mem_nonzeroVectors.mpr hv⟩
  have heq : stabilizer (GL n D) v = stabilizer (GL n D) v' := by
    ext g
    simp only [mem_stabilizer_iff]
    rw [← Subtype.coe_inj, SubMulAction.val_smul]
  rw [heq, index_stabilizer_of_transitive, TauCeti.natCard_nonzeroVectors]

end Matrix.GeneralLinearGroup

namespace MonoidHom

/-- Under surjective simultaneous reduction, the subgroup fixing a specified nonzero vector in
each coordinate has index the product of the numbers of nonzero vectors. The stabilizers are
point stabilizers, not stabilizers of lines. -/
theorem index_comap_pi_stabilizer_generalLinearGroup {G ι : Type*} [Group G] [Fintype ι]
    {n D : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, DivisionRing (D i)]
    (ρ : G →* (∀ i, GL (n i) (D i))) (hρ : Function.Surjective ρ)
    {v : ∀ i, n i → D i} (hv : ∀ i, v i ≠ 0) :
    ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (D i)) (v i)).comap ρ).index =
      ∏ i, (Nat.card (D i) ^ Nat.card (n i) - 1) := by
  rw [Subgroup.index_comap_of_surjective _ hρ, Subgroup.index_pi_univ]
  exact Finset.prod_congr rfl fun i _ ↦ Matrix.GeneralLinearGroup.index_stabilizer_of_ne_zero (hv i)

/-- If each prescribed exponent is strictly smaller than the corresponding matrix rank, the
product of the corresponding powers of the residue sizes is a lower bound on the index. -/
theorem prod_pow_le_index_comap_pi_stabilizer_generalLinearGroup {G ι : Type*}
    [Group G] [Fintype ι] {n D : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, DivisionRing (D i)] [∀ i, Finite (D i)]
    (ρ : G →* (∀ i, GL (n i) (D i))) (hρ : Function.Surjective ρ)
    {v : ∀ i, n i → D i} (hv : ∀ i, v i ≠ 0)
    {e : ι → ℕ} (he : ∀ i, e i < Nat.card (n i)) :
    (∏ i, Nat.card (D i) ^ e i) ≤
      ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (D i)) (v i)).comap ρ).index := by
  rw [ρ.index_comap_pi_stabilizer_generalLinearGroup hρ hv]
  exact Finset.prod_le_prod fun i _ ↦ Nat.le_sub_one_of_lt
    (pow_lt_pow_right₀ (Finite.one_lt_card (α := D i)) (he i))

end MonoidHom
