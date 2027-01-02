/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart.Triangular
import TauCeti.LinearAlgebra.Matrix.Block.FiberDiagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.TorsionFree

/-!
# Levi subgroups of `GL m R` and the projections of the parabolic subgroups onto them

Let `b : m → α` be a ranking of a finite index type by a linear order. The block upper triangular
subgroup `P = TauCeti.blockTriangularGroup R b` of `GL m R` contains the block diagonal subgroup
`M = TauCeti.leviSubgroup b R`. Replacing the entries above the diagonal blocks by zero is a
homomorphism `P → M`. It is the identity on `M`, and its kernel is the block upper unitriangular
subgroup `N = TauCeti.unitriangularSubgroup b R`. So `P` is the semidirect product of `M` and `N`.

For a labelling `b` by any type with decidable equality, not necessarily ordered, the block diagonal
subgroup is the product of the groups `GL {i // b i = a} R` of its diagonal blocks.

The target of the projection is a subgroup of `GL m R`. The same projection with values in the
product of the groups `GL {i // b i = a} R` is `TauCeti.BlockTriangularGroup.diagBlocks`.

## Main definitions

* `TauCeti.BlockTriangularGroup.leviDiagBlock`: a diagonal block of a block diagonal matrix.
* `TauCeti.leviSubgroupMulEquiv R b`: the isomorphism from `leviSubgroup b R` to the product of the
  general linear groups of its diagonal blocks.
* `TauCeti.leviProjection b R`: the homomorphism from `blockTriangularGroup R b` onto
  `leviSubgroup b R`.

## Main results

* `TauCeti.coe_leviSubgroupMulEquiv_symm_apply_apply`: the entries of the block diagonal matrix with
  given blocks. It is compatible with ring homomorphisms (`RingHom.map_leviSubgroupMulEquiv_symm`).
* `TauCeti.leviProjection_inclusion`: the projection is the identity on the Levi subgroup.
* `TauCeti.leviProjection_eq_one_iff`: the kernel is the block upper unitriangular subgroup.
* `TauCeti.map_inclusion_leviProjection`: a homomorphism that is trivial on the block upper
  unitriangular subgroup factors through the projection.
* `TauCeti.leviProjection_mem_blockTriangularGroup_iff`,
  `TauCeti.leviProjection_mem_unitriangularSubgroup_iff`: for a finer ranking `b'`, a block
  triangular matrix lies in the parabolic subgroup of `b'`, or in its unipotent radical, exactly
  when its projection does.
* `TauCeti.coe_blockTriangularGroup_eq_mul`: the factorization `P = M N`.
* `TauCeti.coe_unitriangularSubgroup_eq_mul`: for a finer ranking `b'`, the unipotent radical `N'`
  of the parabolic subgroup of `b'` factors as `N' = (N' ∩ M) N`.
* `TauCeti.unitriangularSubgroup_subgroupOf_leviSubgroup_eq_sup`: the same factorization inside a
  larger standard Levi subgroup.
* `TauCeti.unitriangularSubgroup_subgroupOf_leviSubgroup_self`: a block diagonal matrix that is
  block upper unitriangular for the same ranking is `1`.
* `TauCeti.monoidHom_leviSubgroup_eq_one_of_center`: over a commutative ring where the
  transvections in each block generate the matrices of determinant one, such as a field, a
  homomorphism from the Levi subgroup to a torsion-free monoid is trivial if it is trivial on the
  centre.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

/-! ### The Levi subgroup as a product of general linear groups -/

section Product

variable {m α : Type*} [Fintype m] [DecidableEq m] [DecidableEq α] {R : Type*} [CommRing R]
  {b : m → α}

namespace BlockTriangularGroup

/-- The invertible diagonal block of a Levi matrix at the label `a`. -/
def leviDiagBlock {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α) : GL {i // b i = a} R where
  val := C.val.toSquareBlock b a
  inv := C⁻¹.val.toSquareBlock b a
  val_inv := by
    rw [← toSquareBlock_mul_of_forall_ne_apply_eq_zero _ ((mem_leviSubgroup b).1 (inv_mem hC)),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, toSquareBlock_one]
  inv_val := by
    rw [← toSquareBlock_mul_of_forall_ne_apply_eq_zero _ ((mem_leviSubgroup b).1 hC),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, toSquareBlock_one]

/-- The matrix of a Levi diagonal block is the corresponding square submatrix. -/
@[simp]
theorem coe_leviDiagBlock {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α) :
    (leviDiagBlock hC a).val = C.val.toSquareBlock b a :=
  (rfl)

/-- Entries of a Levi diagonal block are the corresponding entries of the original matrix. -/
@[simp↓]
theorem leviDiagBlock_val_apply {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α)
    (i j : {i // b i = a}) : (leviDiagBlock hC a).val i j = C.val i.val j.val := by
  rw [coe_leviDiagBlock, Matrix.toSquareBlock_def, Matrix.toBlock_apply]

end BlockTriangularGroup

variable (R b) in
/-- **The Levi subgroup is the product of its diagonal blocks**: a block diagonal matrix corresponds
to the family of its diagonal blocks. The labels are not ordered, and there may be infinitely many;
all but finitely many blocks are then empty. -/
def leviSubgroupMulEquiv : leviSubgroup b R ≃* ∀ a, GL {i // b i = a} R where
  toFun g := BlockTriangularGroup.leviDiagBlock g.property
  invFun g := ⟨.mkOfMulEqOne
      (reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b)
        (blockDiagonal' fun a ↦ (g a).val))
      (reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b)
        (blockDiagonal' fun a ↦ (g a)⁻¹.val))
      (by rw [← reindex_blockDiagonal'_mul]; simp [← Pi.one_def]),
    (mem_leviSubgroup b).2 <| reindex_blockDiagonal'_toBlock_eq_iff.1 <| by
      simp only [Units.val_mkOfMulEqOne, ← toSquareBlock_def, toSquareBlock_reindex_blockDiagonal']⟩
  left_inv g := Subtype.ext <| Units.ext <| by
    simp only [Units.val_mkOfMulEqOne, BlockTriangularGroup.coe_leviDiagBlock, toSquareBlock_def]
    exact reindex_blockDiagonal'_toBlock_eq_iff.2 ((mem_leviSubgroup b).1 g.property)
  right_inv g := funext fun a ↦ Units.ext <| by
    rw [BlockTriangularGroup.coe_leviDiagBlock, Units.val_mkOfMulEqOne,
      toSquareBlock_reindex_blockDiagonal']
  map_mul' g h := funext fun a ↦ Units.ext <| by
    rw [Pi.mul_apply, Units.val_mul]
    simp only [BlockTriangularGroup.coe_leviDiagBlock, Subgroup.coe_mul, Units.val_mul]
    exact toSquareBlock_mul_of_forall_ne_apply_eq_zero _ ((mem_leviSubgroup b).1 h.property) a

/-- The component at the label `a` of a block diagonal matrix is its diagonal block at `a`. -/
@[simp]
theorem leviSubgroupMulEquiv_apply (g : leviSubgroup b R) (a : α) :
    leviSubgroupMulEquiv R b g a = BlockTriangularGroup.leviDiagBlock g.property a :=
  (rfl)

/-- The inverse sends a family of invertible matrices to the block diagonal matrix with these
blocks. -/
@[simp]
theorem coe_leviSubgroupMulEquiv_symm_apply (g : ∀ a, GL {i // b i = a} R) :
    (((leviSubgroupMulEquiv R b).symm g : GL m R) : Matrix m m R) =
      reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b)
        (blockDiagonal' fun a ↦ (g a).val) :=
  (rfl)

/-- The diagonal blocks of the block diagonal matrix with the blocks `g a` are the `g a`. -/
@[simp]
theorem BlockTriangularGroup.leviDiagBlock_leviSubgroupMulEquiv_symm
    (g : ∀ a, GL {i // b i = a} R) (a : α) :
    leviDiagBlock ((leviSubgroupMulEquiv R b).symm g).property a = g a := by
  rw [← leviSubgroupMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The entry `(i, j)` of the block diagonal matrix with the blocks `g a` is the corresponding entry
of the block of `i` if `i` and `j` lie in the same block, and zero otherwise. -/
theorem coe_leviSubgroupMulEquiv_symm_apply_apply (g : ∀ a, GL {i // b i = a} R) (i j : m) :
    ((leviSubgroupMulEquiv R b).symm g : GL m R) i j =
      if h : b j = b i then g (b i) ⟨i, rfl⟩ ⟨j, h⟩ else 0 := by
  obtain ⟨C, rfl⟩ := (leviSubgroupMulEquiv R b).surjective g
  rw [MulEquiv.symm_apply_apply]
  split_ifs with h
  · rw [leviSubgroupMulEquiv_apply, BlockTriangularGroup.leviDiagBlock_val_apply]
  · exact (mem_leviSubgroup b).1 C.property i j (Ne.symm h)

/-- The entrywise map of a ring homomorphism sends the block diagonal matrix with the blocks `g a`
to the one with the images of these blocks. -/
@[simp]
theorem _root_.RingHom.map_leviSubgroupMulEquiv_symm {S : Type*} [CommRing S] (f : R →+* S)
    (g : ∀ a, GL {i // b i = a} R) :
    GeneralLinearGroup.map f ((leviSubgroupMulEquiv R b).symm g : GL m R) =
      ((leviSubgroupMulEquiv S b).symm fun a ↦ GeneralLinearGroup.map f (g a) : GL m S) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, coe_leviSubgroupMulEquiv_symm_apply_apply, apply_dite f,
    map_zero]

/-- The block diagonal matrix whose blocks are the restrictions of an invertible diagonal matrix is
that diagonal matrix. -/
@[simp]
theorem coe_leviSubgroupMulEquiv_symm_diagonal (d : m → Rˣ) :
    ((leviSubgroupMulEquiv R b).symm fun _ ↦ GeneralLinearGroup.diagonal fun i ↦ d i : GL m R) =
      GeneralLinearGroup.diagonal d := by
  ext i j
  rw [coe_leviSubgroupMulEquiv_symm_apply_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

omit [DecidableEq α] in
/-- Let `R` be a commutative ring over which, for each diagonal block, the transvections generate
the matrices of determinant one, such as a field, a semilocal ring
(`TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum`) or a Euclidean domain
(`TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain`). A homomorphism from the block diagonal
Levi subgroup to a torsion-free monoid, such as `ℚ≥0`, is trivial as soon as it is trivial on the
centre. -/
theorem monoidHom_leviSubgroup_eq_one_of_center
    (h : ∀ a [Fintype {i // b i = a}],
      elementarySubgroup {i // b i = a} R = GeneralLinearGroup.det.ker)
    {N : Type*} [Monoid N] [IsMulTorsionFree N] {f : leviSubgroup b R →* N}
    (hf : ∀ z ∈ Subgroup.center (leviSubgroup b R), f z = 1) : f = 1 := by
  -- Replace the type `α` of labels by the range of `b`, which is finite.
  wlog hα : Finite α generalizing α
  · have hb : leviSubgroup (Set.rangeFactorization b) R = leviSubgroup b R :=
      (leviSubgroup_comp_of_injective _ Subtype.val_injective R).symm
    -- The block of `a` in the range of `b` is the block of the label `a.val`.
    have h' (a : Set.range b) (p : m → Prop) (hp : p = fun i ↦ b i = a) [Fintype {i // p i}] :
        elementarySubgroup {i // p i} R = GeneralLinearGroup.det.ker := by
      subst hp
      exact h a
    revert f
    rw [← hb]
    exact fun hf ↦ this
      (fun a ↦ h' a (Set.rangeFactorization b · = a) <| funext fun _ ↦ propext Subtype.ext_iff)
      hf inferInstance
  have := Fintype.ofFinite α
  classical
  let ψ := (leviSubgroupMulEquiv R b).symm.toMonoidHom
  have hψ : Function.Surjective ψ := (leviSubgroupMulEquiv R b).symm.surjective
  -- It suffices to consider one block, where the scalar matrices map to the centre.
  refine (MonoidHom.cancel_right hψ).1 <|
    monoidHom_pi_generalLinearGroup_eq_one_of_mulSingle_scalar (fun a ↦ h a) fun a u ↦
      hf _ <| Subgroup.map_center_le_center hψ <| Subgroup.mem_map_of_mem ψ ?_
  rw [Subgroup.center_pi, Subgroup.mulSingle_mem_pi]
  exact fun _ ↦ scalar_mem_center u

end Product

end TauCeti

/-! ### The projection -/

variable {m α : Type*} [LinearOrder α] {b : m → α} {R : Type*}

namespace TauCeti

variable [Fintype m] [DecidableEq m] [CommRing R]

variable (b R) in
/-- **The projection of a standard parabolic subgroup of `GL m R` onto its Levi subgroup**: it
replaces the entries above the diagonal blocks of a block upper triangular matrix by zero. -/
def leviProjection : blockTriangularGroup R b →* leviSubgroup b R where
  toFun p :=
    { val :=
        { val := (p : GL m R).val.blockDiagonalPart b
          inv := (p⁻¹ : GL m R).val.blockDiagonalPart b
          val_inv := by
            rw [← (mem_blockTriangularGroup_iff.1 p.property).blockDiagonalPart_mul
              (mem_blockTriangularGroup_iff.1 (inv_mem p.property)), Units.mul_inv,
              blockDiagonalPart_one]
          inv_val := by
            rw [← (mem_blockTriangularGroup_iff.1 (inv_mem p.property)).blockDiagonalPart_mul
              (mem_blockTriangularGroup_iff.1 p.property), Units.inv_mul, blockDiagonalPart_one] }
      property := (mem_leviSubgroup b).2 fun i j h ↦ by simp [h] }
  map_one' := Subtype.ext <| Units.ext (blockDiagonalPart_one b)
  map_mul' p q := Subtype.ext <| Units.ext <|
    (mem_blockTriangularGroup_iff.1 p.property).blockDiagonalPart_mul
      (mem_blockTriangularGroup_iff.1 q.property)

/-- The matrix of the Levi projection is the block diagonal part. -/
@[simp]
theorem coe_leviProjection (p : blockTriangularGroup R b) :
    ((leviProjection b R p : GL m R) : Matrix m m R) = (p : GL m R).val.blockDiagonalPart b :=
  (rfl)

/-- The Levi projection is the identity on the Levi subgroup. -/
@[simp]
theorem leviProjection_inclusion (g : leviSubgroup b R) :
    leviProjection b R (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) = g :=
  Subtype.ext <| Units.ext <| blockDiagonalPart_eq_of_mem_leviSubgroup b g.property

/-- The Levi projection is surjective. -/
theorem leviProjection_surjective : Function.Surjective (leviProjection b R) :=
  fun g ↦ ⟨_, leviProjection_inclusion g⟩

section Refinement

variable {β : Type*} [LinearOrder β] {b' : m → β} (h : ∀ i j, b i < b j → b' i < b' j)

include h

/-- For a ranking `b'` finer than `b`, a block triangular matrix for `b` is block triangular for
`b'` exactly when its Levi projection is. -/
theorem leviProjection_mem_blockTriangularGroup_iff (p : blockTriangularGroup R b) :
    (leviProjection b R p : GL m R) ∈ blockTriangularGroup R b' ↔
      (p : GL m R) ∈ blockTriangularGroup R b' := by
  rw [mem_blockTriangularGroup_iff, mem_blockTriangularGroup_iff, coe_leviProjection]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [blockDiagonalPart_apply]
  split_ifs with hb
  · rfl
  · have hji : b j < b i :=
      lt_of_le_of_ne (not_lt.1 fun hij' ↦ (h _ _ hij').not_gt hij) (Ne.symm hb)
    exact iff_of_true rfl (mem_blockTriangularGroup_iff.1 p.property hji)

/-- For a ranking `b'` finer than `b`, a block triangular matrix for `b` is block unitriangular for
`b'` exactly when its Levi projection is. -/
theorem leviProjection_mem_unitriangularSubgroup_iff (p : blockTriangularGroup R b) :
    (leviProjection b R p : GL m R) ∈ unitriangularSubgroup b' R ↔
      (p : GL m R) ∈ unitriangularSubgroup b' R := by
  rw [mem_unitriangularSubgroup, mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le,
    blockUnitriangular_iff_forall_le, coe_leviProjection]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [blockDiagonalPart_apply]
  split_ifs with hb
  · rfl
  · have hji : b j < b i :=
      lt_of_le_of_ne (not_lt.1 fun hij' ↦ (h _ _ hij').not_ge hij) (Ne.symm hb)
    rw [one_apply_ne (ne_of_apply_ne b hb)]
    exact iff_of_true rfl (mem_blockTriangularGroup_iff.1 p.property hji)

end Refinement

/-- **The kernel of the Levi projection** is the block upper unitriangular subgroup. -/
@[simp]
theorem leviProjection_eq_one_iff (p : blockTriangularGroup R b) :
    leviProjection b R p = 1 ↔ (p : GL m R) ∈ unitriangularSubgroup b R := by
  rw [← leviProjection_mem_unitriangularSubgroup_iff (fun _ _ ↦ id) p]
  refine ⟨fun hp ↦ hp ▸ one_mem _, fun hp ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hp
  by_cases hij : b i = b j
  · exact hp i j hij.ge
  · exact ((mem_leviSubgroup b).1 (leviProjection b R p).property i j hij).trans
      (one_apply_ne (ne_of_apply_ne b hij)).symm

/-- The kernel of the Levi projection, as a subgroup of the parabolic subgroup. -/
theorem ker_leviProjection :
    (leviProjection b R).ker = (unitriangularSubgroup b R).subgroupOf (blockTriangularGroup R b) :=
  Subgroup.ext leviProjection_eq_one_iff

/-- A homomorphism from the parabolic subgroup that is trivial on the block upper unitriangular
subgroup takes the same value at a matrix and at its Levi projection. -/
theorem map_inclusion_leviProjection {N : Type*} [Monoid N] {f : blockTriangularGroup R b →* N}
    (hf : ∀ u : blockTriangularGroup R b, (u : GL m R) ∈ unitriangularSubgroup b R → f u = 1)
    (p : blockTriangularGroup R b) :
    f (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b R p)) = f p := by
  have h : leviProjection b R
      ((Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b R p))⁻¹ * p) =
        1 := by
    rw [map_mul, map_inv, leviProjection_inclusion, inv_mul_cancel]
  conv_rhs => rw [← mul_inv_cancel_left (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
    (leviProjection b R p)) p, map_mul, hf _ ((leviProjection_eq_one_iff _).1 h), mul_one]

/-- **The Levi decomposition** `P = M N` of a standard parabolic subgroup of `GL m R`. -/
theorem coe_blockTriangularGroup_eq_mul :
    (blockTriangularGroup R b : Set (GL m R)) = leviSubgroup b R * unitriangularSubgroup b R := by
  refine subset_antisymm (fun p hp ↦ ?_) (Set.mul_subset_iff.2 fun g hg u hu ↦
    mul_mem (leviSubgroup_le_blockTriangularGroup hg)
      (unitriangularSubgroup_le_blockTriangularGroup b hu))
  let l := leviProjection b R ⟨p, hp⟩
  let q := (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup l)⁻¹ * ⟨p, hp⟩
  have hq : (q : GL m R) = (l : GL m R)⁻¹ * p := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
  have hl : (l : GL m R)⁻¹ * p ∈ unitriangularSubgroup b R :=
    hq ▸ (leviProjection_eq_one_iff q).1 (by simp [q, l])
  exact Set.mem_mul.2 ⟨l, l.property, _, hl, mul_inv_cancel_left _ _⟩

/-- For a ranking `b'` finer than `b`, the unipotent radical `N'` of the parabolic subgroup of `b'`
is `(N' ∩ M) N`, for the Levi subgroup `M` and the unipotent radical `N` of the parabolic subgroup
of `b`. -/
theorem coe_unitriangularSubgroup_eq_mul {β : Type*} [LinearOrder β] {b' : m → β}
    (h : ∀ i j, b i < b j → b' i < b' j) :
    (unitriangularSubgroup b' R : Set (GL m R)) =
      ((unitriangularSubgroup b' R ⊓ leviSubgroup b R : Subgroup (GL m R)) : Set (GL m R)) *
        unitriangularSubgroup b R := by
  have hle := unitriangularSubgroup_le_of_lt_imp_lt (R := R) h
  rw [Subgroup.inf_mul_assoc _ _ _ hle, ← coe_blockTriangularGroup_eq_mul]
  exact (Set.inter_eq_left.2 ((unitriangularSubgroup_le_blockTriangularGroup b').trans
    (blockTriangularGroup_le_of_lt_imp_lt h))).symm

/-- Let `b'` be a ranking whose partition is finer than that of a labelling `a`, with Levi subgroups
`M' ≤ M`, and let `b''` be a ranking finer than `b'`. Inside `M`, the block upper unitriangular
group for `b''` is generated by its part in `M'` and the block upper unitriangular group for
`b'`. -/
theorem unitriangularSubgroup_subgroupOf_leviSubgroup_eq_sup {β γ δ : Type*} [LinearOrder β]
    [LinearOrder γ] {a : m → δ} {b' : m → β} {b'' : m → γ} (h : ∀ i j, b' i = b' j → a i = a j)
    (h' : ∀ i j, b' i < b' j → b'' i < b'' j) :
    (unitriangularSubgroup b'' R).subgroupOf (leviSubgroup a R) =
      ((unitriangularSubgroup b'' R).subgroupOf (leviSubgroup b' R)).map
          (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h)) ⊔
        (unitriangularSubgroup b' R).subgroupOf (leviSubgroup a R) := by
  refine le_antisymm (fun g hg ↦ ?_) (sup_le
    (Subgroup.map_le_iff_le_comap.2 (Subgroup.comap_inclusion_subgroupOf _ _).ge)
    (Subgroup.comap_mono (unitriangularSubgroup_le_of_lt_imp_lt h')))
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.1 ((coe_unitriangularSubgroup_eq_mul h').subset
    (Subgroup.mem_subgroupOf.1 hg))
  obtain ⟨hx, hxM⟩ := Subgroup.mem_inf.1 hx
  let x' := Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h) ⟨x, hxM⟩
  have hy' : ((x'⁻¹ * g : leviSubgroup a R) : GL m R) = y := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, ← hxy, inv_mul_cancel_left]
  rw [← mul_inv_cancel_left x' g]
  exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hx))
    (Subgroup.mem_subgroupOf.2 (hy' ▸ hy))

/-- The Levi subgroup and the unipotent radical of a standard parabolic subgroup intersect
trivially. -/
@[simp]
theorem unitriangularSubgroup_subgroupOf_leviSubgroup_self :
    (unitriangularSubgroup b R).subgroupOf (leviSubgroup b R) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have h := (leviProjection_eq_one_iff (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
    g)).2 (Subgroup.mem_subgroupOf.1 hg)
  rwa [leviProjection_inclusion] at h

end TauCeti
