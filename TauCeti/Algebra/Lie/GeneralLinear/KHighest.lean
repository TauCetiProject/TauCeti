/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.Algebra.Lie.OnRange
public import TauCeti.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Raising

/-!
# `K`-highest vectors of representations of `gl ι`

Let `ε : ι → Bool` be a signature, splitting the indices into two blocks `ι₊ ⊔ ι₋`. The matrix
units `E a b` with `ε a = ε b` span the block diagonal subalgebra `𝔨 = gl ι₊ × gl ι₋`, the
complexified Lie algebra of the maximal compact subgroup `U(p) × U(q)` of the unitary group
`U(p, q)` of the signature. A map `l : ι → α` to an order fixes the matrix units `E a b` with
`l b < l a` as the raising operators: the root `e_a - e_b` is positive for `l`.

A vector `x` of a representation `ρ : gl ι → End M` is **`K`-highest of weight `ν`** for `ε` and
`l` (`TauCeti.IsKHighest`) when each diagonal matrix unit `E a a` acts on `x` by `ν a`, and every
compact raising operator, `E a b` with `ε a = ε b` and `l b < l a`, kills `x`. The zero vector is
allowed, so for a fixed weight these vectors form a subspace (`TauCeti.isKHighest_zero`,
`TauCeti.IsKHighest.add`, `TauCeti.IsKHighest.smul`). This is the condition that the lowest
`K`-types of discrete series and the joint harmonics of the theta correspondence for unitary dual
pairs are stated with, for the representations on the Fock module of
`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`, which are not module instances
because the same space carries two of them.

For a single block and the order reversing the order of the indices, a nonzero `K`-highest vector
is a highest weight vector of `TauCeti/Algebra/Lie/GeneralLinear/HighestWeight.lean`
(`TauCeti.isGlHighestWeightVector_iff_isKHighest`).

## Main definitions

* `TauCeti.IsKHighest ρ ε l ν x`: `x` is `K`-highest of weight `ν` for `ε` and the order of `l`.

## Main results

* `TauCeti.isKHighest_iff`: the predicate unfolded, with the projections
  `TauCeti.IsKHighest.map_single_self_apply` and `TauCeti.IsKHighest.map_single_apply_eq_zero`.
* `TauCeti.isKHighest_zero`, `TauCeti.IsKHighest.add`, `TauCeti.IsKHighest.smul`: the
  `K`-highest vectors of a weight form a subspace.
* `TauCeti.isGlHighestWeightVector_iff_isKHighest`: highest weight vectors are the nonzero
  `K`-highest vectors for one block.
* `TauCeti.IsKHighest.map_apply_of_blockTriangular`: a block-diagonal `o`-upper-triangular matrix
  `Y` acts on a `K`-highest vector (for `OrderDual.toDual ∘ o`) by `∑ a, ν a * Y a a`.
* `TauCeti.IsKHighest.map`, `TauCeti.IsKHighest.onRange`: a linear map intertwining two
  representations carries `K`-highest vectors to `K`-highest vectors of the same weight, in
  particular for the action `LieHom.onRange` on the range of a linear map.
* `TauCeti.IsKHighest.prodRepresentation`: a pair of `K`-highest vectors of the same weight is
  `K`-highest for `LieHom.prodRepresentation`.
* `TauCeti.exists_mem_ne_zero_forall_map_single_eq_zero`: over a field of characteristic zero, a
  nonzero finite-dimensional subspace stable under the diagonal matrix units and the compact
  raising operators contains a nonzero vector killed by the compact raising operators.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* The predicate corresponds to `New.HCParam.IsKHighest` in
  `src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
* `TauCeti.IsKHighest.map_apply_of_blockTriangular` is adapted from the corresponding triangular
  action lemma in `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC), generalized to any commutative ring `R`, Boolean blocks `ε : ι → Bool`, entrywise
  block-diagonal vanishing, and any injective ranking `o : ι → α` into a linear order `α`.
* `TauCeti.IsKHighest.map` and `TauCeti.IsKHighest.prodRepresentation` are adapted from
  `New.isKHighest_generatedModule` and `New.IsUnitaryCasimirGe.exists_prodL2` in
  `src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated there for the generated submodule of a range and for
  orthogonal sums, and here for any intertwiner and any product.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section KHighest

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module R M] {α : Type*} [LT α]
  {ρ : Matrix ι ι R →ₗ⁅R⁆ Module.End R M} {ε : ι → Bool} {l : ι → α} {ν : ι → R} {x y : M}

/-- A vector `x` of a representation `ρ` of `gl ι` is **`K`-highest of weight `ν`** for the signs
`ε` and the order of `l` when each diagonal matrix unit `E a a` acts on `x` by `ν a` and `x` is
killed by every matrix unit `E a b` with `ε a = ε b` and `l b < l a`: the raising operators for
`l` of the block diagonal subalgebra of the signature `ε`. The zero vector is allowed. -/
def IsKHighest (ρ : Matrix ι ι R →ₗ⁅R⁆ Module.End R M) (ε : ι → Bool) (l : ι → α) (ν : ι → R)
    (x : M) : Prop :=
  (∀ a, ρ (single a a 1) x = ν a • x) ∧
    ∀ a b, ε a = ε b → l b < l a → ρ (single a b 1) x = 0

/-- `TauCeti.IsKHighest` unfolded. The predicate is not exposed, so this is how it is introduced
and eliminated outside this file. -/
theorem isKHighest_iff :
    IsKHighest ρ ε l ν x ↔ (∀ a, ρ (single a a 1) x = ν a • x) ∧
      ∀ a b, ε a = ε b → l b < l a → ρ (single a b 1) x = 0 :=
  Iff.rfl

/-- A weight vector of the diagonal matrix units is a weight vector of the diagonal matrices: if
each `E a a` acts on `x` by `ν a`, then `diagonal y` acts on `x` by `∑ a, y a * ν a`. -/
theorem map_diagonal_apply_of_map_single_self (hx : ∀ a, ρ (single a a 1) x = ν a • x)
    (y : ι → R) : ρ (diagonal y) x = (∑ a, y a * ν a) • x := by
  rw [← sum_single_eq_diagonal, map_sum, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show single a a (y a) = y a • single a a 1 by simp [smul_single], map_smul,
    LinearMap.smul_apply, hx, smul_smul]

namespace IsKHighest

/-- The diagonal matrix unit `E a a` acts on a `K`-highest vector by the `a`-th entry of its
weight. -/
theorem map_single_self_apply (h : IsKHighest ρ ε l ν x) (a : ι) :
    ρ (single a a 1) x = ν a • x :=
  h.1 a

/-- The compact raising operators kill a `K`-highest vector. -/
theorem map_single_apply_eq_zero (h : IsKHighest ρ ε l ν x) {a b : ι} (hab : ε a = ε b)
    (hl : l b < l a) : ρ (single a b 1) x = 0 :=
  h.2 a b hab hl

/-- The sum of two `K`-highest vectors of the same weight is `K`-highest of that weight. -/
theorem add (hx : IsKHighest ρ ε l ν x) (hy : IsKHighest ρ ε l ν y) :
    IsKHighest ρ ε l ν (x + y) :=
  ⟨fun a ↦ by rw [map_add, hx.1 a, hy.1 a, smul_add],
    fun a b hab hl ↦ by rw [map_add, hx.2 a b hab hl, hy.2 a b hab hl, add_zero]⟩

/-- A multiple of a `K`-highest vector is `K`-highest of the same weight. -/
theorem smul (hx : IsKHighest ρ ε l ν x) (c : R) : IsKHighest ρ ε l ν (c • x) :=
  ⟨fun a ↦ by rw [map_smul, hx.1 a, smul_comm], fun a b hab hl ↦ by
    rw [map_smul, hx.2 a b hab hl, smul_zero]⟩

/-- A block-diagonal, `o`-upper-triangular matrix `Y` acts on a `K`-highest vector `x` of weight
`ν` (for Boolean blocks `ε` and the reversed order `OrderDual.toDual ∘ o`) by the scalar
`∑ a, ν a * Y a a`. -/
theorem map_apply_of_blockTriangular {α : Type*} [LinearOrder α] {o : ι → α}
    (hx : IsKHighest ρ ε (OrderDual.toDual ∘ o) ν x) (ho : Function.Injective o)
    {Y : Matrix ι ι R} (hY_block : ∀ i j, ε i ≠ ε j → Y i j = 0)
    (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : ι, ν a * Y a a) • x := by
  have hdiag_part : ρ (Matrix.diagonal fun a ↦ Y a a) x = (∑ a : ι, ν a * Y a a) • x := by
    simpa only [mul_comm] using
      map_diagonal_apply_of_map_single_self hx.map_single_self_apply (fun a ↦ Y a a)
  have hoff_zero : ρ (Y - Matrix.diagonal fun a ↦ Y a a) x = 0 := by
    have hdecomp : Y - Matrix.diagonal (fun a ↦ Y a a) =
        ∑ a : ι, ∑ b : ι,
          (Y - Matrix.diagonal fun a ↦ Y a a) a b • Matrix.single a b (1 : R) := by
      simpa [Matrix.smul_single] using
        Matrix.matrix_eq_sum_single (Y - Matrix.diagonal fun a ↦ Y a a)
    rw [hdecomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    rcases eq_or_ne b a with rfl | hab
    · simp
    · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab.symm, sub_zero]
      by_cases hsign : ε a = ε b
      · obtain hlt | hgt := (ho.ne hab).lt_or_gt
        · rw [hY_tri hlt, zero_smul]
        · rw [hx.map_single_apply_eq_zero hsign (OrderDual.toDual_lt_toDual.2 hgt), smul_zero]
      · rw [hY_block a b hsign, zero_smul]
  have hsplit : Y = (Y - Matrix.diagonal fun a ↦ Y a a) + Matrix.diagonal fun a ↦ Y a a :=
    (sub_add_cancel Y _).symm
  conv_lhs => rw [hsplit]
  rw [map_add, LinearMap.add_apply, hoff_zero, zero_add, hdiag_part]

/-- A linear map `f` with `σ Y (f y) = f (ρ Y y)` carries a `K`-highest vector of weight `ν` for
`ρ` to a `K`-highest vector of weight `ν` for `σ`. -/
theorem map {N : Type*} [AddCommGroup N] [Module R N] {σ : Matrix ι ι R →ₗ⁅R⁆ Module.End R N}
    (hx : IsKHighest ρ ε l ν x) (f : M →ₗ[R] N)
    (hf : ∀ (Y : Matrix ι ι R) (y : M), σ Y (f y) = f (ρ Y y)) :
    IsKHighest σ ε l ν (f x) :=
  isKHighest_iff.2 ⟨fun a ↦ by rw [hf, hx.map_single_self_apply, map_smul],
    fun a b hab hl ↦ by rw [hf, hx.map_single_apply_eq_zero hab hl, map_zero]⟩

/-- A `K`-highest vector `x` of weight `ν` for `ρ` gives the `K`-highest vector `f x` of weight `ν`
for the action `LieHom.onRange` induced by `ρ` on the range of a linear map `f` with stable
kernel. -/
theorem onRange {N : Type*} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (h_ker : ∀ Y : Matrix ι ι R, f.ker ≤ f.ker.comap (ρ Y)) (hx : IsKHighest ρ ε l ν x) :
    IsKHighest (ρ.onRange f h_ker) ε l ν (f.rangeRestrict x) :=
  hx.map f.rangeRestrict (LieHom.onRange_apply ρ f h_ker)

/-- If `x` and `z` are `K`-highest of the same weight `ν` for `ρ` and `σ`, then `(x, z)` is
`K`-highest of weight `ν` for the componentwise action `LieHom.prodRepresentation ρ σ`. -/
theorem prodRepresentation {N : Type*} [AddCommGroup N] [Module R N]
    {σ : Matrix ι ι R →ₗ⁅R⁆ Module.End R N} {z : N} (hx : IsKHighest ρ ε l ν x)
    (hz : IsKHighest σ ε l ν z) : IsKHighest (ρ.prodRepresentation σ) ε l ν (x, z) :=
  isKHighest_iff.2 ⟨fun a ↦ by
      simp [hx.map_single_self_apply, hz.map_single_self_apply],
    fun a b hab hl ↦ by
      simp [hx.map_single_apply_eq_zero hab hl, hz.map_single_apply_eq_zero hab hl]⟩

end IsKHighest

variable (ρ ε l ν) in
/-- The zero vector is `K`-highest of every weight. -/
@[simp]
theorem isKHighest_zero : IsKHighest ρ ε l ν 0 :=
  ⟨fun _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

end KHighest

/-- **Vectors killed by the compact raising operators exist.** Over a field of characteristic
zero, a nonzero finite-dimensional subspace stable under the diagonal matrix units and under the
compact raising operators `E a b` (`ε a = ε b`, `l b < l a`) contains a nonzero vector killed by
all these raising operators. The diagonal matrix units need not have eigenvectors. -/
theorem exists_mem_ne_zero_forall_map_single_eq_zero {F ι M α : Type*} [Field F] [CharZero F]
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module F M] [Preorder α]
    {ρ : Matrix ι ι F →ₗ⁅F⁆ Module.End F M} {ε : ι → Bool} {l : ι → α} {V : Submodule F M}
    [FiniteDimensional F V] (hV : V ≠ ⊥) (hdiag : ∀ a, Set.MapsTo (ρ (single a a 1)) V V)
    (hraise : ∀ a b, ε a = ε b → l b < l a → Set.MapsTo (ρ (single a b 1)) V V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ a b, ε a = ε b → l b < l a → ρ (single a b 1) x = 0 := by
  classical
  -- `2ρ(l)` is a diagonal matrix whose eigenvalues the raising operators increase
  set o : ι → ℤ := twoRhoOn l fun _ _ ↦ True
  obtain ⟨x, hxV, hx0, hx⟩ := Submodule.exists_mem_ne_zero_forall_apply_eq_zero_of_lie_eq_smul hV
    (H := ρ (diagonal fun a ↦ (o a : F)))
    (E := fun q : {q : ι × ι // ε q.1 = ε q.2 ∧ l q.2 < l q.1} ↦ ρ (single q.val.1 q.val.2 1))
    (c := fun q ↦ o q.val.1 - o q.val.2)
    (fun q ↦ two_pos.trans_le <|
      two_le_twoRhoOn_sub_twoRhoOn l _ (fun _ ↦ Iff.rfl) trivial trivial q.property.2)
    (fun q ↦ by
      rw [← LieHom.map_lie, lie_single_of_mem_diagonalCartan (diagonal_mem_diagonalCartan _),
        map_smul, diagonal_apply_eq, diagonal_apply_eq, Int.cast_sub])
    (fun x hx ↦ by
      rw [← sum_single_eq_diagonal, map_sum, LinearMap.sum_apply]
      refine V.sum_mem fun a _ ↦ ?_
      rw [← mul_one (o a : F), ← smul_eq_mul, ← smul_single, map_smul]
      exact V.smul_mem _ (hdiag a hx))
    (fun q ↦ hraise _ _ q.property.1 q.property.2)
  exact ⟨x, hxV, hx0, fun a b hab hl ↦ hx ⟨(a, b), hab, hl⟩⟩

/-! ### Highest weight vectors as `K`-highest vectors -/

section HighestWeight

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
  {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
  [LieModule R (Matrix n n R) M] {mu : n → R} {v : M}

/-- **Highest weight vectors are the nonzero `K`-highest vectors for one block.** For the
signature with a single block, every matrix unit is compact, and the raising operators `E i j`,
`i < j`, of a highest weight vector are those with `l j < l i` for `l` the order-reversing map
`OrderDual.toDual`. -/
theorem isGlHighestWeightVector_iff_isKHighest :
    IsGlHighestWeightVector mu v ↔
      v ≠ 0 ∧ IsKHighest (LieModule.toEnd R (Matrix n n R) M) (fun _ ↦ true) OrderDual.toDual
        mu v := by
  simp only [isGlHighestWeightVector_iff, isKHighest_iff, LieModule.toEnd_apply_apply,
    OrderDual.toDual_lt_toDual, forall_const]

end HighestWeight

end TauCeti
