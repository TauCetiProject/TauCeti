/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Character
public import TauCeti.Algebra.Lie.KacMoody.Verma.Basis
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.EulerProduct

/-!
# The character of a Kac–Moody Verma module

Let `R` be a realization of an integer matrix over a field `K` of characteristic zero, with a
finite index set, and let `𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R`. For a positive root `α`,
its multiplicity `mult α = dim 𝔤_α` may exceed one when `α` is imaginary. This file computes the
formal character of the Verma module `M(λ)`:

$$\operatorname{ch} M(λ) = e^{λ} \prod_{α > 0} (1 - e^{-α})^{-\operatorname{mult} α}.$$

The positive roots counted with multiplicity form the family
`TauCeti.KacMoody.rootFamily R`, indexed by the pairs of a nonzero `α ∈ Q₊` and an index
`j < dim 𝔤_{-α}`. Only finitely many of them lie below a given weight, so it is a
`TauCeti.CartanRealization.IsPartitionFamily`, and its Euler product
`TauCeti.KacMoody.eulerProduct R` is the infinite product `∏_{α > 0} (1 - e^{-α})^{mult α}` in the
character ring. Its coefficient at `e^{-ν}` is that of the finite product over any finite set of
positive roots containing those below `ν` (`TauCeti.KacMoody.coeff_eulerProduct`). It is a unit
(`TauCeti.KacMoody.isUnit_eulerProduct`).

By the Poincaré–Birkhoff–Witt basis of `M(λ)` made of root vectors, `dim M(λ)_μ` is the number of
root partitions of `λ - μ` (`TauCeti.KacMoody.finrank_weightSpace_vermaModule`). So the character
of `M(λ)` is `e^λ` times the partition series of the positive roots
(`TauCeti.KacMoody.formalCharacter_vermaModule`), and the partition series inverts the Euler
product. The Verma character formula follows
(`TauCeti.KacMoody.formalCharacter_vermaModule_mul_eulerProduct` and
`TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul_ringInverse`). In particular all
Verma characters are shifts of one another,
`ch M(λ) = e^λ ch M(0)` (`TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul`).

The weight `λ` is required to vanish on the kernel of `TauCeti.KacMoody.cartanElement`, the
condition for the generator of `M(λ)` to be nonzero; for a generalized Cartan matrix every `λ`
satisfies it, by `TauCeti.KacMoody.cartanElement_injective`.

## Main definitions

* `TauCeti.KacMoody.rootFamily R`: the positive roots counted with multiplicity.
* `TauCeti.KacMoody.eulerProduct R`: the Euler product `∏_{α > 0} (1 - e^{-α})^{mult α}`.

## Main results

* `TauCeti.KacMoody.coeff_eulerProduct`: the Euler product is computed by finite products.
* `TauCeti.KacMoody.formalCharacter_vermaModule`: `ch M(λ)` is `e^λ` times the partition series
  of the positive roots.
* `TauCeti.KacMoody.formalCharacter_vermaModule_mul_eulerProduct`:
  `ch M(λ) ∏_{α > 0} (1 - e^{-α})^{mult α} = e^λ`.
* `TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul_ringInverse`:
  `ch M(λ) = e^λ ∏_{α > 0} (1 - e^{-α})^{-mult α}`.
* `TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul`: `ch M(λ) = e^λ ch M(0)`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.7 (the character of a Verma
  module).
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

variable (R) in
/-- The **Euler product** `∏_{α > 0} (1 - e^{-α})^{mult α}` over the positive roots counted with
multiplicity, an element of the character ring. It is computed by finite products
(`TauCeti.KacMoody.coeff_eulerProduct`), and its inverse is the partition series of the positive
roots (`TauCeti.KacMoody.ringInverse_eulerProduct`). -/
noncomputable def eulerProduct : R.CharacterRing ℤ :=
  CartanRealization.eulerProduct (isPartitionFamily_rootFamily R)

/-- **The Euler product of the positive roots is computed by finite products**: for a finite set
`T` of nonzero elements of `Q₊` containing every nonzero `α ∈ Q₊` with `α ≤ ν`, the coefficient of
`∏_{α > 0} (1 - e^{-α})^{mult α}` at `e^{-ν}` is that of `∏_{α ∈ T} (1 - e^{-α})^{dim 𝔤_α}`. -/
theorem coeff_eulerProduct {ν : Module.Dual K H} {T : Finset (Module.Dual K H)}
    (hT : ∀ α ∈ T, α ∈ R.posRootCone ∧ α ≠ 0)
    (hTν : ∀ α, α ∈ R.posRootCone → α ≠ 0 → ν - α ∈ R.posRootCone → α ∈ T) :
    (eulerProduct R).coeff (toConeExponent (-ν)) =
      (∏ α ∈ T, (1 - R.formalExp ℤ (.ofAdd (-α))) ^ finrank K (rootSpace R α)).coeff
        (toConeExponent (-ν)) := by
  classical
  rw [eulerProduct, CartanRealization.coeff_eulerProduct (isPartitionFamily_rootFamily R)
    (s := (T.subtype fun α ↦ α ∈ R.posRootCone ∧ α ≠ 0).sigma fun _ ↦ Finset.univ)
    fun i hi ↦ Finset.mem_sigma.mpr ⟨Finset.mem_subtype.mpr
      (hTν _ i.fst.property.1 i.fst.property.2 hi), Finset.mem_univ _⟩,
    Finset.prod_sigma]
  simp only [rootFamily_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    finrank_rootSpace_neg]
  rw [Finset.prod_subtype_eq_prod_filter
    (fun α ↦ (1 - R.formalExp ℤ (.ofAdd (-α))) ^ finrank K (rootSpace R α)),
    Finset.filter_true_of_mem hT]

/-- The Euler product of the positive roots is a unit of the character ring. -/
theorem isUnit_eulerProduct : IsUnit (eulerProduct R) :=
  CartanRealization.isUnit_eulerProduct _

/-- The inverse of the Euler product `∏_{α > 0} (1 - e^{-α})^{mult α}` is the partition series of
the positive roots, whose coefficient at `e^{-ν}` is Kostant's partition function of `ν`. -/
theorem ringInverse_eulerProduct :
    Ring.inverse (eulerProduct R) =
      CartanRealization.partitionSeries (isPartitionFamily_rootFamily R) :=
  CartanRealization.ringInverse_eulerProduct _

/-! ### The Verma character -/

/-- **The character of a Verma module is a shifted partition series**: `ch M(λ)` is `e^λ` times
`∑_ν P(ν) e^{-ν}`, where `P(ν)` counts the root partitions of `ν`. -/
theorem formalCharacter_vermaModule {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) *
        CartanRealization.partitionSeries (isPartitionFamily_rootFamily R) := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  have e : (toConeExponent μ : R.CharacterExponent) =
      toConeExponent (μ - lam) + toConeExponent lam := by
    rw [← toConeExponent_add, sub_add_cancel]
  rw [coeff_formalCharacter, finrank_weightSpace_vermaModule hlam,
    CartanRealization.formalExp_ofAdd, e, HahnSeries.coeff_single_mul_add, one_mul,
    CartanRealization.coeff_partitionSeries, neg_sub]
  simp only [rootFamily_apply]

/-- **The Verma character formula**: `ch M(λ) ∏_{α > 0} (1 - e^{-α})^{mult α} = e^λ`. -/
theorem formalCharacter_vermaModule_mul_eulerProduct {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) * eulerProduct R =
      R.formalExp ℤ (.ofAdd lam) := by
  rw [formalCharacter_vermaModule hlam, mul_assoc, eulerProduct,
    CartanRealization.partitionSeries_mul_eulerProduct, mul_one]

/-- **The Verma character formula**: `ch M(λ) = e^λ ∏_{α > 0} (1 - e^{-α})^{-mult α}`. -/
theorem formalCharacter_vermaModule_eq_formalExp_mul_ringInverse {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) * Ring.inverse (eulerProduct R) := by
  rw [ringInverse_eulerProduct, formalCharacter_vermaModule hlam]

/-- **Verma characters are shifts of each other**: `ch M(λ) = e^λ ch M(0)`. -/
theorem formalCharacter_vermaModule_eq_formalExp_mul {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) * formalCharacter (isCategoryO_vermaModule R 0) := by
  rw [formalCharacter_vermaModule hlam, formalCharacter_vermaModule (by simp), ofAdd_zero,
    map_one, one_mul]

end TauCeti.KacMoody
