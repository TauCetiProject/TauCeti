/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.FreeAbelianGroup.Basic
import TauCeti.GroupTheory.FreeGroup.GeneratorEquiv

import TauCeti.GroupTheory.Commutator.Basic

/-!
# The abelianization of a free group

The abelianization of a group with a free basis is a free abelian group with basis the classes of
the same elements (`FreeGroupBasis.abelianizationBasis`). In particular the abelianization of a
free group, written additively, is a free `ℤ`-module.

The free abelian group `FreeAddCommGroup α` has unique division
(`FreeAddCommGroup.instHasUniqueDiv`), and it is by definition the additive version of the
abelianization of the free group `FreeGroup α`. Hence the abelianization of every free group has
unique roots, and in particular is torsion-free: if `g ^ n` lies in the commutator subgroup of a
free group for some `n ≠ 0`, then so does `g`.

## Main results

* `FreeGroupBasis.abelianizationBasis`: the classes of the elements of a free basis form a basis
  of the abelianization as a `ℤ`-module.
* `FreeGroup.expSum`: the exponent-sum homomorphism `F_ι →* ℤ^ι`, `g_i ↦ e_i`, which is the
  coordinate map of that basis for the standard basis of `F_ι` (`FreeGroup.expSum_eq_repr`).
* `FreeGroupBasis.expSum_repr`: exponent sums in any free basis give the coordinates of the
  corresponding class in the abelianization.
* `FreeGroup.lift_apply_eq_prod_zpow`: a homomorphism from `F_ι` to a commutative group sends `w`
  to the product of the images of the generators raised to their exponent sums in `w`.
* `FreeGroup.ker_expSum`: the kernel of `expSum` is the commutator subgroup.
* `FreeGroup.liftOfIsAbelianization`: pairwise commuting images of the generators descend along any
  surjection out of `F_ι` with kernel the commutator subgroup, such as `expSum` for finite `ι`.
* `FreeGroup.isAbelianization_expSum`: for finite `ι`, `expSum` exhibits `ℤ^ι` as the
  abelianization of `F_ι`.
* `FreeGroup.expSum_eq_toFinsupp`: exponent sums are the coefficients of the image of a word in
  Mathlib's free abelian group `FreeAddCommGroup ι`.
* `TauCeti.instModuleFreeAbelianization`: the abelianization of a free group is a free
  `ℤ`-module.
* `IsFreeGroup.instHasUniqueRootsAbelianization`: the abelianization of a free group has unique
  roots.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 1.2, p. 42 (the abelianization of a free group is free
  abelian on the same basis).
-/

public section

namespace IsFreeGroup

/-- The abelianization of a free group has unique roots: `a ^ n = b ^ n` with `n ≠ 0` forces
`a = b`. In particular it is torsion-free. -/
instance instHasUniqueRootsAbelianization {G : Type*} [Group G] [IsFreeGroup G] :
    HasUniqueRoots (Group.Abelianization G) :=
  -- `FreeCommGroup α` is defined as `Group.Abelianization (FreeGroup α)`.
  let e : Group.Abelianization G ≃* Multiplicative (FreeAddCommGroup (Generators G)) :=
    (toFreeGroup G).abelianizationCongr.trans FreeCommGroup.freeCommGroupEquivMultiplicative
  e.injective.hasUniqueRoots e.toMonoidHom

end IsFreeGroup

namespace FreeGroupBasis

variable {ι H : Type*} [Group H]

/-- **The abelianization of a free group is free abelian on the same basis.** For a free basis `b`
of `H`, the classes of the elements `b i` form a basis of the abelianization of `H`, written
additively, as a `ℤ`-module. -/
noncomputable def abelianizationBasis (b : FreeGroupBasis ι H) :
    Module.Basis ι ℤ (Additive (Group.Abelianization H)) :=
  -- `FreeCommGroup ι` is by definition `Group.Abelianization (FreeGroup ι)`.
  (FreeAddCommGroup.basis ι).map
    (FreeAddCommGroup.freeAddCommGroupEquivAdditive.trans
      b.repr.symm.abelianizationCongr.toAdditive).toIntLinearEquiv

@[simp]
theorem abelianizationBasis_apply (b : FreeGroupBasis ι H) (i : ι) :
    b.abelianizationBasis i = .ofMul (.of (b i)) := by
  rw [abelianizationBasis, Module.Basis.map_apply, FreeAddCommGroup.basis_apply]
  -- `FreeAddCommGroup.of i` is by definition the additive class of `FreeGroup.of i`, which the
  -- abelianized isomorphism sends to the class of `b.repr.symm (FreeGroup.of i) = b i`.
  rfl

/-- For the standard basis of a free group, the basis of the abelianization consists of the
classes of the generators. -/
theorem abelianizationBasis_ofFreeGroup_apply (i : ι) :
    (ofFreeGroup ι).abelianizationBasis i = .ofMul (.of (FreeGroup.of i)) := by
  rw [abelianizationBasis_apply, ofFreeGroup_apply]

end FreeGroupBasis

namespace TauCeti

/-- The abelianization of a free group is a free `ℤ`-module. -/
instance instModuleFreeAbelianization {H : Type*} [Group H] [IsFreeGroup H] :
    Module.Free ℤ (Additive (Group.Abelianization H)) :=
  .of_basis (IsFreeGroup.basis H).abelianizationBasis

end TauCeti

/-! ### Exponent sums -/

namespace FreeGroup

/-- The kernel contains the commutator subgroup exactly when generator images commute. -/
theorem commutator_le_ker_iff_commute {ι K : Type*} [Group K] (φ : FreeGroup ι →* K) :
    commutator (FreeGroup ι) ≤ φ.ker ↔ ∀ i j, Commute (φ (of i)) (φ (of j)) := by
  constructor
  · intro h i j
    apply φ.commutatorElement_mem_ker_iff.mp
    exact h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  · intro hφ
    have h := TauCeti.commutator_closure_closure_le
      (X := Set.range (@FreeGroup.of ι)) (Y := Set.range (@FreeGroup.of ι)) (N := φ.ker)
      Subgroup.le_normalizer_of_normal Subgroup.le_normalizer_of_normal (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact φ.commutatorElement_mem_ker_iff.mpr (hφ i j))
    rw [FreeGroup.closure_range_of] at h
    exact h

/-- Pairwise commuting elements `f i` of a group `K` define a homomorphism out of any quotient
`q : FreeGroup ι →* G` by the commutator subgroup, sending `q (of i)` to `f i`. For pairwise
commuting permutations `f i` of a type `X`, `MulAction.compHom X` turns it into an action of `G`
on `X`. -/
noncomputable def liftOfIsAbelianization {ι G K : Type*} [Group G] [Group K]
    (q : FreeGroup ι →* G) (hq : Group.IsAbelianization q)
    (f : ι → K) (hf : ∀ i j, Commute (f i) (f j)) : G →* K :=
  q.liftOfSurjective hq.surjective
    ⟨lift f, hq.ker_eq ▸ (commutator_le_ker_iff_commute (lift f)).mpr
      (by simpa only [lift_apply_of])⟩

@[simp]
theorem liftOfIsAbelianization_apply {ι G K : Type*} [Group G] [Group K]
    (q : FreeGroup ι →* G) (hq : Group.IsAbelianization q)
    (f : ι → K) (hf : ∀ i j, Commute (f i) (f j)) (w : FreeGroup ι) :
    liftOfIsAbelianization q hq f hf (q w) = lift f w :=
  q.liftOfRightInverse_comp_apply _ _ _ w

@[simp↓]
theorem liftOfIsAbelianization_apply_of {ι G K : Type*} [Group G] [Group K]
    (q : FreeGroup ι →* G) (hq : Group.IsAbelianization q)
    (f : ι → K) (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    liftOfIsAbelianization q hq f hf (q (of i)) = f i := by
  rw [liftOfIsAbelianization_apply, lift_apply_of]

/-- A homomorphism out of an abelianization is determined by the generator images. -/
theorem liftOfIsAbelianization_unique {ι G K : Type*} [Group G] [Group K]
    (q : FreeGroup ι →* G) (hq : Group.IsAbelianization q)
    (f : ι → K) (hf : ∀ i j, Commute (f i) (f j)) (φ : G →* K)
    (hφ : ∀ i, φ (q (of i)) = f i) : φ = liftOfIsAbelianization q hq f hf := by
  apply MonoidHom.ext
  intro x
  obtain ⟨w, rfl⟩ := hq.surjective x
  rw [liftOfIsAbelianization_apply]
  exact lift_unique (φ.comp q) hφ (x := w)

variable {ι : Type*} [DecidableEq ι]

/-- The **exponent-sum homomorphism** `F_ι →* ℤ^ι`, sending the generator `g_j` to the `j`-th
standard basis vector. Its `i`-th coordinate is the exponent sum of `g_i`. -/
def expSum : FreeGroup ι →* Multiplicative (ι → ℤ) :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (Pi.single j 1)

@[simp]
theorem expSum_of (j : ι) : expSum (FreeGroup.of j) = Multiplicative.ofAdd (Pi.single j 1) := by
  simp [expSum]

/-- A homomorphism from `F_ι` to a commutative group sends a word `w` to the product of the
images of the generators raised to their exponent sums in `w`. -/
theorem lift_apply_eq_prod_zpow [Fintype ι] {G : Type*} [CommGroup G] (f : ι → G)
    (w : FreeGroup ι) : lift f w = ∏ i, f i ^ (expSum w).toAdd i := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp [Pi.single_apply]
  | inv_of j ih => simp [ih, Finset.prod_inv_distrib]
  | mul x y hx hy => simp [hx, hy, _root_.zpow_add, Finset.prod_mul_distrib]

/-- The exponent-sum homomorphism factors through the abelianization as the coordinate map of the
basis of the classes of the generators. -/
theorem expSum_eq_repr (w : FreeGroup ι) :
    (expSum w).toAdd =
      ⇑((FreeGroupBasis.ofFreeGroup ι).abelianizationBasis.repr
        (.ofMul (Group.Abelianization.of w))) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    rw [expSum_of, toAdd_ofAdd, ← FreeGroupBasis.abelianizationBasis_ofFreeGroup_apply,
      Module.Basis.repr_self, Finsupp.coe_single]
  | inv_of j ih =>
    simp only [_root_.map_inv, toAdd_inv, ih, ofMul_inv, _root_.map_neg, FunLike.coe_neg]
  | mul x y hx hy =>
    simp only [_root_.map_mul, toAdd_mul, hx, hy, ofMul_mul, _root_.map_add, FunLike.coe_add]

/-- Every vector of `ℤ^ι`, for finite `ι`, is the exponent-sum vector of some word. -/
theorem expSum_surjective [Finite ι] : Function.Surjective (expSum (ι := ι)) := by
  intro v
  obtain ⟨x, hx⟩ := (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis.equivFun.surjective v.toAdd
  obtain ⟨w, hw⟩ := Group.Abelianization.surjective_of _ x.toMul
  refine ⟨w, Multiplicative.toAdd.injective ?_⟩
  rw [expSum_eq_repr, hw, ofMul_toMul, ← hx]
  ext i
  rw [Module.Basis.equivFun_apply]

/-- The kernel of the exponent-sum homomorphism is the commutator subgroup. -/
theorem ker_expSum : (expSum (ι := ι)).ker = commutator (FreeGroup ι) := by
  ext w
  rw [MonoidHom.mem_ker, ← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← toAdd_eq_zero,
    expSum_eq_repr, FunLike.coe_zero_iff, LinearEquiv.map_eq_zero_iff, ofMul_eq_zero]

/-- **Exponent sums are the abelianization of a free group of finite rank.** The exponent-sum
homomorphism is surjective onto `ℤ^ι` with kernel the commutator subgroup, so
`isAbelianization_expSum.mulEquiv : Abelianization (FreeGroup ι) ≃* Multiplicative (ι → ℤ)`
identifies the abelianization with `ℤ^ι`, sending the class of `w` to `expSum w`. -/
theorem isAbelianization_expSum [Finite ι] : Group.IsAbelianization (expSum (ι := ι)) :=
  ⟨expSum_surjective, ker_expSum⟩

/-- The descended homomorphism sends the unit vector at `i` to the chosen generator image. -/
@[simp]
theorem liftOfIsAbelianization_expSum_single [Finite ι] {K : Type*} [Group K] (f : ι → K)
    (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    liftOfIsAbelianization expSum isAbelianization_expSum f hf
      (Multiplicative.ofAdd (Pi.single i 1)) = f i := by
  rw [← expSum_of, liftOfIsAbelianization_apply_of]

/-- Exponent sums are the coefficients in Mathlib's free abelian group: the exponent sum of `g_i`
in `w` is the coefficient of `i` in the image of the class of `w` under Mathlib's identification
`FreeCommGroup.freeCommGroupEquivMultiplicative` of
`FreeCommGroup ι = Abelianization (FreeGroup ι)` with `Multiplicative (FreeAddCommGroup ι)`. -/
theorem expSum_eq_toFinsupp (w : FreeGroup ι) :
    (expSum w).toAdd = ⇑(FreeAddCommGroup.toFinsupp
      (FreeCommGroup.freeCommGroupEquivMultiplicative (α := ι)
        (Group.Abelianization.of w)).toAdd) := by
  rw [expSum_eq_repr, FreeGroupBasis.abelianizationBasis, Module.Basis.map_repr]
  simp only [FreeGroupBasis.ofFreeGroup, MulEquiv.refl_symm, Group.abelianizationCongr_refl,
    FreeAddCommGroup.basis, LinearEquiv.trans_apply, AddEquiv.coe_symm_toIntLinearEquiv,
    AddEquiv.coe_toIntLinearEquiv, FreeAddCommGroup.equivFinsupp_apply, DFunLike.coe_fn_eq]
  -- The two identifications of `FreeCommGroup ι` with `FreeAddCommGroup ι` agree; the remaining
  -- equivalence is the identity.
  exact congrArg FreeAddCommGroup.toFinsupp
    (FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul _)


end FreeGroup

namespace FreeGroupBasis

variable {ι G : Type*} [Group G] [DecidableEq ι]

/-- Exponent sums in the word representing `g` in a free basis are the coordinates of its
class in the corresponding basis of the abelianization. -/
theorem expSum_repr (b : FreeGroupBasis ι G) (g : G) :
    (FreeGroup.expSum (b.repr g)).toAdd =
      ⇑(b.abelianizationBasis.repr (.ofMul (Group.Abelianization.of g))) := by
  let e : Additive (Group.Abelianization G) ≃ₗ[ℤ]
      Additive (Group.Abelianization (FreeGroup ι)) :=
    b.repr.abelianizationCongr.toAdditive.toIntLinearEquiv
  have he : b.abelianizationBasis.repr = e.trans (ofFreeGroup ι).abelianizationBasis.repr := by
    refine Module.Basis.repr_eq_iff'.mpr fun i => ?_
    rw [LinearEquiv.trans_apply, ← Module.Basis.apply_eq_iff]
    simp [e]
  rw [FreeGroup.expSum_eq_repr, he]
  simp [e]

end FreeGroupBasis
