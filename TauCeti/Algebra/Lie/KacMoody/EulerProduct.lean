/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.RootSpace
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.EulerProduct

/-!
# The Euler product of the positive roots of a Kac–Moody algebra

Let `R` be a realization of an integer matrix over a field `K` of characteristic zero, with a
finite index set, and let `𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R`. For a positive root `α`,
its multiplicity `mult α = dim 𝔤_α` may exceed one when `α` is imaginary.

The positive roots counted with multiplicity form the family
`TauCeti.KacMoody.rootFamily R`, indexed by the pairs of a nonzero `α ∈ Q₊` and an index
`j < dim 𝔤_{-α}`. Only finitely many of them lie below a given weight, so it is a
`TauCeti.CartanRealization.IsPartitionFamily`, and its Euler product
`TauCeti.KacMoody.eulerProduct R S` is the infinite product `∏_{α > 0} (1 - e^{-α})^{mult α}` in
the character ring with coefficients in a commutative ring `S`. Its coefficient at `e^{-ν}` is
that of the finite product over any finite set of nonzero elements of `Q₊` containing the positive
roots below `ν` (`TauCeti.KacMoody.coeff_eulerProduct`). It is a unit
(`TauCeti.KacMoody.isUnit_eulerProduct`), whose inverse is the partition series of the positive
roots, with Kostant's partition function as coefficients
(`TauCeti.KacMoody.ringInverse_eulerProduct`).

## Main definitions

* `TauCeti.KacMoody.rootFamily R`: the positive roots counted with multiplicity.
* `TauCeti.KacMoody.eulerProduct R S`: the Euler product `∏_{α > 0} (1 - e^{-α})^{mult α}`.

## Main results

* `TauCeti.KacMoody.isPartitionFamily_rootFamily`: the positive roots counted with multiplicity
  form a partition family.
* `TauCeti.KacMoody.coeff_eulerProduct`: the Euler product is computed by finite products.
* `TauCeti.KacMoody.isUnit_eulerProduct` and `TauCeti.KacMoody.ringInverse_eulerProduct`: the
  Euler product is a unit, with inverse the partition series of the positive roots.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.7.
-/

public section

open Module TauCeti.ConeExponent

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}

/-! ### The positive roots counted with multiplicity -/

variable (R) in
/-- The **positive roots counted with multiplicity**: the family indexed by the pairs of a nonzero
element `α` of the positive root cone `Q₊` and an index `j < dim 𝔤_{-α}`, sending such a pair to
`α`. Each positive root `α` appears `mult α` times, and the other elements of `Q₊` do not appear.
Its partitions index the Poincaré–Birkhoff–Witt basis of a Verma module. -/
def rootFamily : (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
    Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) → Module.Dual K H :=
  fun i ↦ i.fst

@[simp]
theorem rootFamily_apply (i : Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
    Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) :
    rootFamily R i = i.fst := (rfl)

variable [CharZero K]

variable (R) in
/-- The positive roots counted with multiplicity are nonzero elements of `Q₊`, only finitely many
of them below any weight. -/
theorem isPartitionFamily_rootFamily : R.IsPartitionFamily (rootFamily R) where
  mem_posRootCone i := i.fst.property.1
  ne_zero i := i.fst.property.2
  finite_setOf_sub_mem ν := by
    have hfin : {α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0} |
        ν - α ∈ R.posRootCone}.Finite :=
      (R.finite_setOf_mem_posRootCone_sub_mem ν).preimage Subtype.val_injective.injOn |>.subset
        fun α hα ↦ ⟨α.property.1, hα⟩
    refine (hfin.biUnion fun α _ ↦ Set.finite_range (Sigma.mk α)).subset fun i hi ↦ ?_
    exact Set.mem_biUnion (x := i.fst) hi ⟨i.snd, rfl⟩

variable [Finite I]

/-! ### The Euler product of the positive roots -/

variable (R) (S : Type*) [CommRing S]

/-- The **Euler product** `∏_{α > 0} (1 - e^{-α})^{mult α}` over the positive roots counted with
multiplicity, an element of the character ring with coefficients in `S`. It is computed by finite
products (`TauCeti.KacMoody.coeff_eulerProduct`), and its inverse is the partition series of the
positive roots (`TauCeti.KacMoody.ringInverse_eulerProduct`). -/
noncomputable def eulerProduct : R.CharacterRing S :=
  CartanRealization.eulerProduct S (isPartitionFamily_rootFamily R)

/-- The Euler product of the positive roots is the Euler product of the partition family
`TauCeti.KacMoody.rootFamily R`. -/
theorem eulerProduct_def :
    eulerProduct R S = CartanRealization.eulerProduct S (isPartitionFamily_rootFamily R) :=
  (rfl)

variable {R}

/-- **The Euler product of the positive roots is computed by finite products**: for a finite set
`T` of nonzero elements of `Q₊` containing every positive root `α ≤ ν`, that is every nonzero
`α ∈ Q₊` with `α ≤ ν` and `dim 𝔤_α ≠ 0`, the coefficient of `∏_{α > 0} (1 - e^{-α})^{mult α}` at
`e^{-ν}` is that of `∏_{α ∈ T} (1 - e^{-α})^{dim 𝔤_α}`. -/
theorem coeff_eulerProduct {ν : Module.Dual K H} {T : Finset (Module.Dual K H)}
    (hT : ∀ α ∈ T, α ∈ R.posRootCone ∧ α ≠ 0)
    (hTν : ∀ α, α ∈ R.posRootCone → α ≠ 0 → finrank K (rootSpace R α) ≠ 0 →
      ν - α ∈ R.posRootCone → α ∈ T) :
    (eulerProduct R S).coeff (toConeExponent (-ν)) =
      (∏ α ∈ T, (1 - R.formalExp S (.ofAdd (-α))) ^ finrank K (rootSpace R α)).coeff
        (toConeExponent (-ν)) := by
  classical
  rw [eulerProduct_def, CartanRealization.coeff_eulerProduct S (isPartitionFamily_rootFamily R)
    (s := (T.subtype fun α ↦ α ∈ R.posRootCone ∧ α ≠ 0).sigma fun _ ↦ Finset.univ)
    fun i hi ↦ Finset.mem_sigma.mpr ⟨Finset.mem_subtype.mpr
      (hTν _ i.fst.property.1 i.fst.property.2 (by simpa using i.snd.pos.ne') hi),
      Finset.mem_univ _⟩,
    Finset.prod_sigma]
  simp only [rootFamily_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    finrank_rootSpace_neg]
  rw [Finset.prod_subtype_eq_prod_filter
    (fun α ↦ (1 - R.formalExp S (.ofAdd (-α))) ^ finrank K (rootSpace R α)),
    Finset.filter_true_of_mem hT]

/-- The Euler product of the positive roots is a unit of the character ring. -/
theorem isUnit_eulerProduct : IsUnit (eulerProduct R S) :=
  CartanRealization.isUnit_eulerProduct S _

/-- The inverse of the Euler product `∏_{α > 0} (1 - e^{-α})^{mult α}` is the partition series of
the positive roots, whose coefficient at `e^{-ν}` is Kostant's partition function of `ν`. -/
theorem ringInverse_eulerProduct :
    Ring.inverse (eulerProduct R S) =
      CartanRealization.partitionSeries S (isPartitionFamily_rootFamily R) :=
  CartanRealization.ringInverse_eulerProduct S _

end TauCeti.KacMoody
