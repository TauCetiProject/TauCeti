/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The Kottwitz homomorphism of a Levi subgroup of `GL_n`

Let `R` be a commutative ring with a valuation `v` in `ℤᵐ⁰`, and let `M` be the Levi subgroup of
`GL_m(R)` of the block diagonal matrices for a labelling `ν` of the indices. It is the product of
the groups `GL` of the blocks, and its Kottwitz homomorphism sends a matrix to the orders of the
determinants of its blocks. It refines the Kottwitz homomorphism of `GL_m(R)`, the order of the
determinant.

## Main definitions

* `TauCeti.leviKottwitzHom`: the Kottwitz homomorphism of `M`.

## Main results

* `TauCeti.toAdd_leviKottwitzHom_apply`: its component at a label is the order of the determinant of
  the block.
* `TauCeti.sum_toAdd_leviKottwitzHom`: the sum of the components is the Kottwitz homomorphism of
  `GL_m(R)`.
* `TauCeti.leviKottwitzHom_leviSubgroupMap`: it is compatible with ring homomorphisms that
  preserve the valuations.
* `TauCeti.leviKottwitzHom_eq_one_of_mem_range`: it is trivial on the matrices that are integral
  together with their inverse.
* `TauCeti.toAdd_leviKottwitzHom_iwahoriWeylLift`: its value at the lift of an element of the
  Iwahori–Weyl group of `M`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, §7.
-/

public section

open Matrix TauCeti.GeneralLinear WithZero

namespace TauCeti

variable {m α R : Type*} [Fintype m] [DecidableEq m] [DecidableEq α] [CommRing R]
  (v : Valuation R ℤᵐ⁰) (ν : m → α)

/-- **The Kottwitz homomorphism of a Levi subgroup of `GL_m`**: it sends a block diagonal matrix to
the family of the orders of the determinants of its blocks. -/
def leviKottwitzHom : leviSubgroup ν R →* (α → Multiplicative ℤ) :=
  MonoidHom.pi fun a ↦ (GeneralLinearGroup.kottwitzHom v).comp <| MonoidHom.toHomUnits
    { toFun g := g.val.val.toSquareBlock ν a
      map_one' := toBlock_one_self _
      map_mul' g h := by
        simpa using toSquareBlock_mul_mul_of_blockDiagonal a g.val.val 1 h.val.val
          ((mem_leviSubgroup ν).1 g.property) ((mem_leviSubgroup ν).1 h.property) }

/-- The component of the Kottwitz homomorphism at the label `a` is the order of the determinant of
the block `a`. -/
@[simp]
theorem toAdd_leviKottwitzHom_apply (g : leviSubgroup ν R) (a : α) :
    (leviKottwitzHom v ν g a).toAdd = v.ord (g.val.val.toSquareBlock ν a).det := by
  simp [leviKottwitzHom]

/-- **The Kottwitz homomorphism of `GL_m` on a Levi subgroup**: the order of the determinant is the
sum of the orders of the determinants of the blocks. -/
theorem sum_toAdd_leviKottwitzHom (g : leviSubgroup ν R) :
    ∑ a ∈ Finset.univ.image ν, (leviKottwitzHom v ν g a).toAdd =
      (GeneralLinearGroup.kottwitzHom v g.val).toAdd := by
  have hdet : g.val.val.det = ∏ a ∈ Finset.univ.image ν, (g.val.val.toSquareBlock ν a).det := by
    -- a linear order of the labels makes the matrix block upper triangular
    let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
    convert (mem_blockTriangularGroup_iff.1
      (leviSubgroup_le_blockTriangularGroup g.property)).det
  have hunit : IsUnit (∏ a ∈ Finset.univ.image ν, (g.val.val.toSquareBlock ν a).det) := by
    rw [← hdet, ← GeneralLinearGroup.val_det_apply]
    exact (GeneralLinearGroup.det g.val).isUnit
  rw [GeneralLinearGroup.toAdd_kottwitzHom_apply, hdet,
    v.ord_prod _ fun a ha ↦ ((IsUnit.prod_iff.1 hunit a ha).map v).ne_zero]
  simp

variable {v}

/-- A ring homomorphism which preserves the valuations preserves the Kottwitz homomorphism. -/
theorem leviKottwitzHom_leviSubgroupMap {S : Type*} [CommRing S] {v' : Valuation S ℤᵐ⁰}
    {f : R →+* S} (hv : ∀ x, v' (f x) = v x) (g : leviSubgroup ν R) :
    leviKottwitzHom v' ν (leviSubgroupMap ν f g) = leviKottwitzHom v ν g := by
  ext a
  rw [toAdd_leviKottwitzHom_apply, toAdd_leviKottwitzHom_apply, coe_leviSubgroupMap,
    GeneralLinearGroup.val_map_apply, toSquareBlock_def, det_map_toSquareBlockProp,
    Valuation.ord_def, hv, ← Valuation.ord_def, toSquareBlock_def]

/-- The Kottwitz homomorphism is trivial on the block diagonal matrices that are integral together
with their inverse: the images of the invertible matrices over a ring `S` under a homomorphism
`f : S →+* R` whose values have valuation at most one. -/
theorem leviKottwitzHom_eq_one_of_mem_range {S : Type*} [CommRing S] {f : S →+* R}
    (hf : ∀ x, v (f x) ≤ 1) {g : leviSubgroup ν R}
    (hg : (g : GL m R) ∈ (GeneralLinearGroup.map (n := m) f).range) :
    leviKottwitzHom v ν g = 1 := by
  funext a
  have hnonneg {g : leviSubgroup ν R}
      (hg : (g : GL m R) ∈ (GeneralLinearGroup.map (n := m) f).range) :
      0 ≤ (leviKottwitzHom v ν g a).toAdd := by
    obtain ⟨g₀, hg₀⟩ := hg
    rw [toAdd_leviKottwitzHom_apply, ← hg₀, GeneralLinearGroup.val_map_apply, toSquareBlock_def,
      det_map_toSquareBlockProp, Valuation.ord_def, neg_nonneg]
    by_cases h : v (f (g₀.val.toBlock (ν · = a) (ν · = a)).det) = 0
    · simp [h]
    · simpa using (log_le_log h one_ne_zero).2 (hf _)
  have hinv := hnonneg (g := g⁻¹) (inv_mem hg)
  rw [map_inv, Pi.inv_apply, toAdd_inv, neg_nonneg] at hinv
  exact Multiplicative.toAdd.injective (le_antisymm hinv (hnonneg hg))

/-- **The Kottwitz homomorphism on the Iwahori–Weyl group of a Levi subgroup.** If the permutation
of `w` preserves the labels, then the component at the label `a` of the Kottwitz homomorphism at the
lift of `w` for `u` is the sum of the exponents of `u` in the rows with label `a`, multiplied by the
order of `u`. -/
theorem toAdd_leviKottwitzHom_iwahoriWeylLift {u : Rˣ}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm m) m}
    (hν : ∀ i, ν (w.right i) = ν i) (a : α) :
    (leviKottwitzHom v ν ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩ a).toAdd =
      (∑ i with ν i = a, -(w.left i).toAdd) * v.ord (u : R) := by
  rw [toAdd_leviKottwitzHom_apply, toSquareBlock_def]
  exact ord_det_toBlock_iwahoriWeylLift v u (P := (ν · = a)) fun i ↦ by rw [hν]

end TauCeti
