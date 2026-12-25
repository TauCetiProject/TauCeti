/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

/-!
# Orthogonal sums of integral lattices

The orthogonal sum has product carrier and block-diagonal form, the product
`LinearMap.BilinForm.prod` of the two ambient forms. This file constructs the lattice,
its canonical carrier maps and product bases, and proves several invariant laws: rank is additive,
Gram matrices are block diagonal, determinant and discriminant are multiplicative, and evenness,
positive definiteness and nondegeneracy are componentwise. Orthogonal sums are functorial under
lattice isometries and are associative and commutative up to canonical lattice isometry, and the
product of the isometry groups `O(L) × O(M)` embeds in `O(L ⊕ M)`, acting componentwise. This
embedding need not be onto: when the ambient space of `L` is nonzero, the factor swap of `L ⊕ L`
is a self-isometry of `L ⊕ L` outside the range of `O(L) × O(L) → O(L ⊕ L)`. Conversely, an
isometry of orthogonal sums that maps each summand into the corresponding summand is a product.
The radical is the product of the component radicals, and the signature is componentwise additive.

## Main definitions

* `TauCeti.IntegralLattice.orthogonalSum`: the orthogonal sum lattice.
* `TauCeti.IntegralLattice.orthogonalSumCarrierEquiv`: the carrier-product equivalence.
* `TauCeti.IntegralLattice.orthogonalSumInl`, `TauCeti.IntegralLattice.orthogonalSumInr`: the
  canonical inclusions of the summands.
* `TauCeti.IntegralLattice.orthogonalSumFst`, `TauCeti.IntegralLattice.orthogonalSumSnd`: the
  canonical projections onto the summands.
* `TauCeti.IntegralLattice.orthogonalSumBasis`: the product of two carrier bases.
* `TauCeti.IntegralLattice.orthogonalSumCarrierIsometry`: the carrier-product equivalence as an
  isometry of integral forms.
* `TauCeti.IntegralLattice.Isometry.orthogonalSum`: the product of two lattice isometries.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumComm`: the canonical commutativity isometry.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumAssoc`: the canonical associativity isometry.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumHom`: the embedding `O(L) × O(M) →* O(L ⊕ M)`.

## Main statements

* `TauCeti.IntegralLattice.isEven_orthogonalSum_iff`,
  `TauCeti.IntegralLattice.isPosDef_orthogonalSum_iff`,
  `TauCeti.IntegralLattice.nondegenerate_orthogonalSum_iff`: evenness, positive definiteness and
  nondegeneracy of an orthogonal sum are componentwise.
* `TauCeti.IntegralLattice.radical_orthogonalSum`: the radical is the product of the radicals.
* `TauCeti.IntegralLattice.signature_orthogonalSum`: signature is additive componentwise.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumHom_injective`: `O(L) × O(M)` embeds in
  `O(L ⊕ M)`.
* `TauCeti.IntegralLattice.Isometry.exists_eq_orthogonalSum`: an isometry `L ⊕ M → L' ⊕ M'`
  mapping `L` into `L'` and `M` into `M'` is an orthogonal sum of isometries.
* `TauCeti.IntegralLattice.Isometry.exists_eq_orthogonalSum_of_map_range_le`: the same, for an
  isometry mapping the copy of `L` into the copy of `L'` and the copy of `M` into that of `M'`.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
* The isometry constructions follow Mathlib's `QuadraticMap.IsometryEquiv.prod` and `prodComm` in
  `Mathlib/LinearAlgebra/QuadraticForm/Prod.lean`.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v w x y z

variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The orthogonal sum of two integral lattices: the product carrier with the block-diagonal
product form. -/
def orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) : IntegralLattice (V × W) where
  carrier := L.carrier.prod M.carrier
  form := L.form.prod M.form
  isFullLattice := inferInstance
  isSymm := LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨L.isSymm, M.isSymm⟩
  le_dual := by
    intro p hp
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro q hq
    rw [LinearMap.BilinForm.prod_apply]
    exact Submodule.add_mem _ (L.le_dual hp.1 q.1 hq.1) (M.le_dual hp.2 q.2 hq.2)

/-- The carrier of an orthogonal sum is the product of the carriers. -/
@[simp]
theorem orthogonalSum_carrier (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).carrier = L.carrier.prod M.carrier :=
  (rfl)

/-- The form of an orthogonal sum is the product of the two forms. -/
@[simp]
theorem orthogonalSum_form (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).form = L.form.prod M.form :=
  (rfl)

/-- The carrier of an orthogonal sum is canonically the product of the carrier types. -/
def orthogonalSumCarrierEquiv (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M ≃ₗ[ℤ] L × M :=
  (LinearEquiv.ofEq _ _ (L.orthogonalSum_carrier M)).trans
    (Submodule.prodEquiv L.carrier M.carrier)

/-- The canonical inclusion of the first carrier into an orthogonal sum. -/
def orthogonalSumInl (L : IntegralLattice V) (M : IntegralLattice W) :
    L →ₗ[ℤ] L.orthogonalSum M where
  toFun a := ⟨(a, 0), Submodule.mem_prod.mpr ⟨a.property, M.carrier.zero_mem⟩⟩
  map_add' := by intro a b; apply Subtype.ext; ext <;> simp
  map_smul' := by intro c a; apply Subtype.ext; ext <;> simp

/-- The canonical inclusion of the second carrier into an orthogonal sum. -/
def orthogonalSumInr (L : IntegralLattice V) (M : IntegralLattice W) :
    M →ₗ[ℤ] L.orthogonalSum M where
  toFun b := ⟨(0, b), Submodule.mem_prod.mpr ⟨L.carrier.zero_mem, b.property⟩⟩
  map_add' := by intro a b; apply Subtype.ext; ext <;> simp
  map_smul' := by intro c a; apply Subtype.ext; ext <;> simp

/-- The canonical first projection from the carrier of an orthogonal sum. -/
def orthogonalSumFst (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M →ₗ[ℤ] L :=
  (LinearMap.fst ℤ L M).comp (orthogonalSumCarrierEquiv L M).toLinearMap

/-- The canonical second projection from the carrier of an orthogonal sum. -/
def orthogonalSumSnd (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M →ₗ[ℤ] M :=
  (LinearMap.snd ℤ L M).comp (orthogonalSumCarrierEquiv L M).toLinearMap

/-- The first inclusion is `a ↦ (a, 0)` on ambient vectors. -/
@[simp] theorem orthogonalSumInl_apply (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    (orthogonalSumInl L M a : V × W) = ((a : V), 0) := by
  rfl

/-- The second inclusion is `b ↦ (0, b)` on ambient vectors. -/
@[simp] theorem orthogonalSumInr_apply (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    (orthogonalSumInr L M b : V × W) = (0, (b : W)) := by
  rfl

/-- The first projection is the first component of the carrier-product equivalence. -/
@[simp] theorem orthogonalSumFst_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    orthogonalSumFst L M p = (orthogonalSumCarrierEquiv L M p).1 := (rfl)

/-- The second projection is the second component of the carrier-product equivalence. -/
@[simp] theorem orthogonalSumSnd_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    orthogonalSumSnd L M p = (orthogonalSumCarrierEquiv L M p).2 := (rfl)

/-- The carrier-product equivalence sends the first inclusion of `a` to `(a, 0)`. -/
@[simp]
theorem orthogonalSumCarrierEquiv_inl (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    orthogonalSumCarrierEquiv L M (orthogonalSumInl L M a) = (a, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [orthogonalSumCarrierEquiv]

/-- The carrier-product equivalence sends the second inclusion of `b` to `(0, b)`. -/
@[simp]
theorem orthogonalSumCarrierEquiv_inr (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    orthogonalSumCarrierEquiv L M (orthogonalSumInr L M b) = (0, b) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [orthogonalSumCarrierEquiv]

/-- The first projection of the first inclusion is the identity. -/
theorem orthogonalSumFst_inl (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    orthogonalSumFst L M (orthogonalSumInl L M a) = a := by
  simp

/-- The first projection of the second inclusion is zero. -/
theorem orthogonalSumFst_inr (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    orthogonalSumFst L M (orthogonalSumInr L M b) = 0 := by
  simp

/-- The second projection of the first inclusion is zero. -/
theorem orthogonalSumSnd_inl (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    orthogonalSumSnd L M (orthogonalSumInl L M a) = 0 := by
  simp

/-- The second projection of the second inclusion is the identity. -/
theorem orthogonalSumSnd_inr (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    orthogonalSumSnd L M (orthogonalSumInr L M b) = b := by
  simp

/-- The first inclusion into an orthogonal sum is injective. -/
theorem orthogonalSumInl_injective (L : IntegralLattice V) (M : IntegralLattice W) :
    Function.Injective (orthogonalSumInl L M) := fun a b h ↦ by
  simpa only [orthogonalSumFst_inl] using congrArg (orthogonalSumFst L M) h

/-- The second inclusion into an orthogonal sum is injective. -/
theorem orthogonalSumInr_injective (L : IntegralLattice V) (M : IntegralLattice W) :
    Function.Injective (orthogonalSumInr L M) := fun a b h ↦ by
  simpa only [orthogonalSumSnd_inr] using congrArg (orthogonalSumSnd L M) h

/-- The first component of the carrier-product equivalence, read in the ambient space, is the first
coordinate. -/
@[simp]
theorem coe_orthogonalSumCarrierEquiv_fst (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) : ((orthogonalSumCarrierEquiv L M p).1 : V) = p.val.1 := by
  simp [orthogonalSumCarrierEquiv]

/-- The second component of the carrier-product equivalence, read in the ambient space, is the
second coordinate. -/
@[simp]
theorem coe_orthogonalSumCarrierEquiv_snd (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) : ((orthogonalSumCarrierEquiv L M p).2 : W) = p.val.2 := by
  simp [orthogonalSumCarrierEquiv]

/-- The inverse of the carrier-product equivalence, read in the ambient space. -/
@[simp]
theorem coe_orthogonalSumCarrierEquiv_symm_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (a : L) (b : M) :
    ((orthogonalSumCarrierEquiv L M).symm (a, b) : V × W) = ((a : V), (b : W)) := by
  apply Prod.ext
  · rw [← coe_orthogonalSumCarrierEquiv_fst]
    simp
  · rw [← coe_orthogonalSumCarrierEquiv_snd]
    simp

/-- A vector in an orthogonal sum is the sum of the inclusions of its two projections. -/
theorem orthogonalSumInl_fst_add_inr_snd_eq (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    orthogonalSumInl L M (orthogonalSumFst L M p) +
        orthogonalSumInr L M (orthogonalSumSnd L M p) = p := by
  apply Subtype.ext
  ext <;> simp

/-- The product of carrier bases is a basis of the orthogonal sum carrier. -/
noncomputable def orthogonalSumBasis {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) :
    Basis (I ⊕ J) ℤ (L.orthogonalSum M) :=
  (e.prod f).map (orthogonalSumCarrierEquiv L M).symm

/-- The product basis at a left index is the first inclusion of the corresponding basis vector. -/
@[simp]
theorem orthogonalSumBasis_apply_inl {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) (i : I) :
    orthogonalSumBasis L M e f (Sum.inl i) = orthogonalSumInl L M (e i) := by
  apply (orthogonalSumCarrierEquiv L M).injective
  simp [orthogonalSumBasis]

/-- The product basis at a right index is the second inclusion of the corresponding basis vector. -/
@[simp]
theorem orthogonalSumBasis_apply_inr {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) (j : J) :
    orthogonalSumBasis L M e f (Sum.inr j) = orthogonalSumInr L M (f j) := by
  apply (orthogonalSumCarrierEquiv L M).injective
  simp [orthogonalSumBasis]

/-- The integral form of an orthogonal sum is the sum of its two component forms. -/
@[simp]
theorem integralForm_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    (p q : L.orthogonalSum M) :
    (L.orthogonalSum M).integralForm p q =
      L.integralForm (orthogonalSumFst L M p) (orthogonalSumFst L M q) +
        M.integralForm (orthogonalSumSnd L M p) (orthogonalSumSnd L M q) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, integralForm_cast, orthogonalSum_form, LinearMap.BilinForm.prod_apply,
    orthogonalSumFst_apply, orthogonalSumSnd_apply, coe_orthogonalSumCarrierEquiv_fst,
    coe_orthogonalSumCarrierEquiv_snd]

/-- The integral form on two pairs transported to an orthogonal sum is componentwise. -/
theorem integralForm_orthogonalSumCarrierEquiv_symm (L : IntegralLattice V)
    (M : IntegralLattice W) (p q : L × M) :
    (L.orthogonalSum M).integralForm ((orthogonalSumCarrierEquiv L M).symm p)
        ((orthogonalSumCarrierEquiv L M).symm q) =
      L.integralForm p.1 q.1 + M.integralForm p.2 q.2 := by
  simp only [integralForm_orthogonalSum, orthogonalSumFst_apply, orthogonalSumSnd_apply,
    LinearEquiv.apply_symm_apply]

/-- The carrier-product equivalence preserves the integral forms of an orthogonal sum. -/
def orthogonalSumCarrierIsometry (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).integralForm.IsometryEquiv (L.integralForm.prod M.integralForm) where
  toLinearEquiv := L.orthogonalSumCarrierEquiv M
  map_app' x y := by
    simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      LinearMap.BilinForm.prod_apply, orthogonalSumFst_apply,
      orthogonalSumSnd_apply] using (L.integralForm_orthogonalSum M x y).symm

/-- The integral carrier isometry acts by the carrier-product equivalence. -/
@[simp]
theorem orthogonalSumCarrierIsometry_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (x : L.orthogonalSum M) :
    L.orthogonalSumCarrierIsometry M x = L.orthogonalSumCarrierEquiv M x :=
  (rfl)

/-- The inverse integral carrier isometry adds the two canonical inclusions. -/
@[simp]
theorem orthogonalSumCarrierIsometry_symm_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (x : L) (y : M) :
    (L.orthogonalSumCarrierIsometry M).symm (x, y) =
      L.orthogonalSumInl M x + L.orthogonalSumInr M y := by
  apply (L.orthogonalSumCarrierIsometry M).toLinearEquiv.symm_apply_eq.mpr
  simp only [LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv,
    orthogonalSumCarrierIsometry_apply, map_add, orthogonalSumCarrierEquiv_inl,
    orthogonalSumCarrierEquiv_inr, Prod.mk_add_mk, add_zero, zero_add]

/-- The rational norm of an orthogonal-sum vector is the sum of its component norms. -/
@[simp]
theorem norm_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) (p : V × W) :
    (L.orthogonalSum M).norm p = L.norm p.1 + M.norm p.2 := by
  simp only [norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply]

/-- The integral norm of an orthogonal-sum vector is the sum of its component norms. -/
@[simp]
theorem integralNorm_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    (L.orthogonalSum M).integralNorm p =
      L.integralNorm (orthogonalSumFst L M p) +
        M.integralNorm (orthogonalSumSnd L M p) := by
  simpa only [integralNorm_apply] using integralForm_orthogonalSum L M p p

/-- The rank of an orthogonal sum is the sum of the ranks. -/
@[simp]
theorem finrank_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    Module.finrank ℤ (L.orthogonalSum M) = Module.finrank ℤ L + Module.finrank ℤ M := by
  rw [LinearEquiv.finrank_eq (orthogonalSumCarrierEquiv L M), Module.finrank_prod]

/-- In product bases, the Gram matrix of an orthogonal sum is block diagonal. -/
theorem gramMatrix_orthogonalSum {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) :
    (L.orthogonalSum M).gramMatrix (orthogonalSumBasis L M e f) =
      Matrix.fromBlocks (L.gramMatrix e) 0 0 (M.gramMatrix f) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [gramMatrix_apply, Matrix.fromBlocks]

/-- The Gram determinant of an orthogonal sum in product bases is the product of the two Gram
determinants. -/
theorem gramDet_orthogonalSum {I : Type w} {J : Type x} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : IntegralLattice V) (M : IntegralLattice W)
    (e : Basis I ℤ L) (f : Basis J ℤ M) :
    (L.orthogonalSum M).gramDet (orthogonalSumBasis L M e f) = L.gramDet e * M.gramDet f := by
  rw [gramDet_def, gramMatrix_orthogonalSum, Matrix.det_fromBlocks_zero₂₁, gramDet_def,
    gramDet_def]

/-- The signed determinant of an orthogonal sum is multiplicative. -/
@[simp]
theorem determinant_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).determinant = L.determinant * M.determinant := by
  classical
  let e := Module.Free.chooseBasis ℤ L
  let f := Module.Free.chooseBasis ℤ M
  rw [(L.orthogonalSum M).determinant_eq_gramDet (orthogonalSumBasis L M e f),
    gramDet_orthogonalSum, ← L.determinant_eq_gramDet e, ← M.determinant_eq_gramDet f]

/-- The nonnegative discriminant of an orthogonal sum is multiplicative. -/
@[simp]
theorem discriminant_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).discriminant = L.discriminant * M.discriminant := by
  rw [discriminant_def, determinant_orthogonalSum, Int.natAbs_mul, discriminant_def,
    discriminant_def]

/-- An orthogonal sum is even exactly when both summands are even. -/
@[simp]
theorem isEven_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsEven ↔ L.IsEven ∧ M.IsEven := by
  classical
  let e := Module.Free.chooseBasis ℤ L
  let f := Module.Free.chooseBasis ℤ M
  constructor
  · intro h
    have hs := (isEven_iff_basis (L.orthogonalSum M) (orthogonalSumBasis L M e f)).mp h
    exact ⟨(isEven_iff_basis L e).mpr fun i ↦ by
        simpa using hs (Sum.inl i),
      (isEven_iff_basis M f).mpr fun j ↦ by
        simpa using hs (Sum.inr j)⟩
  · rintro ⟨hL, hM⟩
    apply (isEven_iff_basis (L.orthogonalSum M) (orthogonalSumBasis L M e f)).mpr
    intro i
    rcases i with i | j
    · simpa using (isEven_iff_basis L e).mp hL i
    · simpa using (isEven_iff_basis M f).mp hM j

/-- An orthogonal sum is positive definite exactly when both summands are. -/
@[simp]
theorem isPosDef_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsPosDef ↔ L.IsPosDef ∧ M.IsPosDef := by
  rw [IsPosDef, orthogonalSum_form, LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticMap.posDef_prod_iff]

/-- The ambient form of an orthogonal sum is nondegenerate exactly when both summand forms are. -/
theorem nondegenerate_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).form.Nondegenerate ↔
      L.form.Nondegenerate ∧ M.form.Nondegenerate := by
  rw [orthogonalSum_form, LinearMap.BilinForm.nondegenerate_prod_iff]

/-- The orthogonal sum of two nondegenerate integral lattices is nondegenerate. -/
instance instIsNondegenerateOrthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    [L.IsNondegenerate] [M.IsNondegenerate] : (L.orthogonalSum M).IsNondegenerate :=
  ⟨(L.nondegenerate_orthogonalSum_iff M).mpr
    ⟨L.form_nondegenerate, M.form_nondegenerate⟩⟩

/-- An orthogonal sum of integral lattices is nondegenerate exactly when both summands are. -/
@[simp]
theorem isNondegenerate_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsNondegenerate ↔ L.IsNondegenerate ∧ M.IsNondegenerate := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hM⟩ ↦ inferInstance⟩
  obtain ⟨hL, hM⟩ := (L.nondegenerate_orthogonalSum_iff M).mp h.nondegenerate
  exact ⟨⟨hL⟩, ⟨hM⟩⟩

/-! ## Radical and signature -/

/-- The radical of an orthogonal sum is the product of the component radicals. -/
@[simp]
theorem radical_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).radical = L.radical.prod M.radical := by
  rw [← (L.orthogonalSum M).radical_toQuadraticMap, orthogonalSum_form,
    LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticMap.radical_prod, L.radical_toQuadraticMap, M.radical_toQuadraticMap]

/-- The positive index of an orthogonal sum is the sum of the positive indices. -/
@[simp]
theorem sigPos_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).sigPos = L.sigPos + M.sigPos := by
  let _ := L.finiteDimensional
  let _ := M.finiteDimensional
  rw [sigPos, orthogonalSum_form,
    LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigPos_prod]

/-- The negative index of an orthogonal sum is the sum of the negative indices. -/
@[simp]
theorem sigNeg_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).sigNeg = L.sigNeg + M.sigNeg := by
  let _ := L.finiteDimensional
  let _ := M.finiteDimensional
  rw [sigNeg, orthogonalSum_form,
    LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigNeg_prod]

/-- The null index of an orthogonal sum is the sum of the null indices. -/
@[simp]
theorem sigNull_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).sigNull = L.sigNull + M.sigNull := by
  let _ := L.finiteDimensional
  let _ := M.finiteDimensional
  rw [sigNull, radical_orthogonalSum, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- The signature of an orthogonal sum is the componentwise sum of the two signatures. -/
@[simp]
theorem signature_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).signature =
      (L.sigPos + M.sigPos, L.sigNull + M.sigNull, L.sigNeg + M.sigNeg) := by
  simp only [signature, sigPos_orthogonalSum, sigNull_orthogonalSum, sigNeg_orthogonalSum]

/-! ## Isometries of orthogonal sums -/

section Isometry

variable {X : Type w} {Y : Type x} {U : Type y} {Z : Type z}
variable [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}
variable {L' : IntegralLattice X} {M' : IntegralLattice Y}

/-- The orthogonal sum of two integral-lattice isometries. -/
def orthogonalSum (f : Isometry L L') (g : Isometry M M') :
    Isometry (L.orthogonalSum M) (L'.orthogonalSum M') where
  toIsometryEquiv :=
    { toLinearEquiv := (f : V ≃ₗ[ℚ] X).prodCongr (g : W ≃ₗ[ℚ] Y)
      map_app' := by
        intro p q
        simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply]
        exact congrArg₂ (· + ·) (f.map_app p.1 q.1) (g.map_app p.2 q.2) }
  map_carrier := by
    -- Expose the restricted product linear map to reuse `LinearMap.prodMap_map_prod`.
    change (L.carrier.prod M.carrier).map
        (LinearMap.prodMap (((f : V ≃ₗ[ℚ] X).restrictScalars ℤ).toLinearMap)
          (((g : W ≃ₗ[ℚ] Y).restrictScalars ℤ).toLinearMap)) =
      L'.carrier.prod M'.carrier
    rw [LinearMap.prodMap_map_prod, f.map_carrier, g.map_carrier]

/-- The product isometry acts componentwise on the ambient product. -/
@[simp]
theorem orthogonalSum_apply (f : Isometry L L') (g : Isometry M M') (p : V × W) :
    f.orthogonalSum g p = (f p.1, g p.2) :=
  (rfl)

/-- Product isometries commute with the first canonical carrier inclusion. -/
@[simp]
theorem orthogonalSum_carrierEquiv_inl (f : Isometry L L') (g : Isometry M M') (a : L) :
    (f.orthogonalSum g).carrierEquiv (orthogonalSumInl L M a) =
      orthogonalSumInl L' M' (f.carrierEquiv a) := by
  apply Subtype.ext
  simp only [Isometry.coe_carrierEquiv_apply, orthogonalSumInl_apply,
    orthogonalSum_apply, map_zero]

/-- Product isometries commute with the second canonical carrier inclusion. -/
@[simp]
theorem orthogonalSum_carrierEquiv_inr (f : Isometry L L') (g : Isometry M M') (b : M) :
    (f.orthogonalSum g).carrierEquiv (orthogonalSumInr L M b) =
      orthogonalSumInr L' M' (g.carrierEquiv b) := by
  apply Subtype.ext
  simp only [Isometry.coe_carrierEquiv_apply, orthogonalSumInr_apply,
    orthogonalSum_apply, map_zero]

/-- Product isometries commute with the canonical carrier-product equivalence. -/
@[simp]
theorem orthogonalSumCarrierEquiv_carrierEquiv (f : Isometry L L') (g : Isometry M M')
    (p : L.orthogonalSum M) :
    orthogonalSumCarrierEquiv L' M' ((f.orthogonalSum g).carrierEquiv p) =
      (f.carrierEquiv (orthogonalSumFst L M p), g.carrierEquiv (orthogonalSumSnd L M p)) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [coe_orthogonalSumCarrierEquiv_fst, Isometry.coe_carrierEquiv_apply,
      orthogonalSum_apply, orthogonalSumFst_apply]
  · apply Subtype.ext
    simp only [coe_orthogonalSumCarrierEquiv_snd, Isometry.coe_carrierEquiv_apply,
      orthogonalSum_apply, orthogonalSumSnd_apply]

/-- Product isometries commute with the first canonical carrier projection. -/
theorem orthogonalSumFst_carrierEquiv (f : Isometry L L') (g : Isometry M M')
    (p : L.orthogonalSum M) :
    orthogonalSumFst L' M' ((f.orthogonalSum g).carrierEquiv p) =
      f.carrierEquiv (orthogonalSumFst L M p) := by
  simpa only [orthogonalSumFst_apply] using
    congrArg Prod.fst (orthogonalSumCarrierEquiv_carrierEquiv f g p)

/-- Product isometries commute with the second canonical carrier projection. -/
theorem orthogonalSumSnd_carrierEquiv (f : Isometry L L') (g : Isometry M M')
    (p : L.orthogonalSum M) :
    orthogonalSumSnd L' M' ((f.orthogonalSum g).carrierEquiv p) =
      g.carrierEquiv (orthogonalSumSnd L M p) := by
  simpa only [orthogonalSumSnd_apply] using
    congrArg Prod.snd (orthogonalSumCarrierEquiv_carrierEquiv f g p)

/-- The product of identity isometries is the identity of the orthogonal sum. -/
@[simp]
theorem orthogonalSum_refl (L : IntegralLattice V) (M : IntegralLattice W) :
    (Isometry.refl L).orthogonalSum (Isometry.refl M) =
      Isometry.refl (L.orthogonalSum M) := by
  apply Isometry.ext
  intro p
  simp only [orthogonalSum_apply, Isometry.refl_apply]

/-- The inverse of a product isometry is the product of the inverse isometries. -/
@[simp]
theorem orthogonalSum_symm (f : Isometry L L') (g : Isometry M M') :
    (f.orthogonalSum g).symm = f.symm.orthogonalSum g.symm := by
  apply Isometry.ext
  intro p
  rw [Isometry.coe_symm, orthogonalSum_apply]
  simp only [orthogonalSum, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
  rw [Isometry.coe_symm f, Isometry.coe_symm g]

/-- Product isometries preserve composition componentwise. -/
@[simp]
theorem orthogonalSum_trans {L'' : IntegralLattice U} {M'' : IntegralLattice Z}
    (f : Isometry L L') (g : Isometry M M')
    (f' : Isometry L' L'') (g' : Isometry M' M'') :
    (f.orthogonalSum g).trans (f'.orthogonalSum g') =
      (f.trans f').orthogonalSum (g.trans g') := by
  apply Isometry.ext
  intro p
  simp only [Isometry.trans_apply, orthogonalSum_apply]

/-- Orthogonal sum is commutative up to the canonical factor-swapping lattice isometry. -/
def orthogonalSumComm (L : IntegralLattice V) (M : IntegralLattice W) :
    Isometry (L.orthogonalSum M) (M.orthogonalSum L) where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.prodComm ℚ V W
      map_app' := by
        intro p q
        simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply]
        exact add_comm _ _ }
  map_carrier := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.2, hq.1⟩
    · intro hp
      exact ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, rfl⟩

/-- The commutativity isometry swaps the two ambient components. -/
@[simp]
theorem orthogonalSumComm_apply (L : IntegralLattice V) (M : IntegralLattice W) (p : V × W) :
    orthogonalSumComm L M p = (p.2, p.1) :=
  (rfl)

/-- The commutativity isometry exchanges the canonical carrier inclusions. -/
@[simp]
theorem orthogonalSumComm_carrierEquiv_inl (L : IntegralLattice V) (M : IntegralLattice W)
    (a : L) :
    (orthogonalSumComm L M).carrierEquiv (orthogonalSumInl L M a) =
      orthogonalSumInr M L a := by
  apply Subtype.ext
  simp only [Isometry.coe_carrierEquiv_apply, orthogonalSumInl_apply,
    orthogonalSumInr_apply, orthogonalSumComm_apply]

/-- The commutativity isometry exchanges the canonical carrier inclusions. -/
@[simp]
theorem orthogonalSumComm_carrierEquiv_inr (L : IntegralLattice V) (M : IntegralLattice W)
    (b : M) :
    (orthogonalSumComm L M).carrierEquiv (orthogonalSumInr L M b) =
      orthogonalSumInl M L b := by
  apply Subtype.ext
  simp only [Isometry.coe_carrierEquiv_apply, orthogonalSumInr_apply,
    orthogonalSumInl_apply, orthogonalSumComm_apply]

/-- The commutativity isometry maps the first summand of `L ⊕ M` onto the second summand of
`M ⊕ L`. -/
theorem map_range_orthogonalSumInl_orthogonalSumComm (L : IntegralLattice V)
    (M : IntegralLattice W) :
    (LinearMap.range (orthogonalSumInl L M)).map (orthogonalSumComm L M).carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInr M L) := by
  rw [← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (orthogonalSumComm_carrierEquiv_inl L M))

/-- The commutativity isometry maps the second summand of `L ⊕ M` onto the first summand of
`M ⊕ L`. -/
theorem map_range_orthogonalSumInr_orthogonalSumComm (L : IntegralLattice V)
    (M : IntegralLattice W) :
    (LinearMap.range (orthogonalSumInr L M)).map (orthogonalSumComm L M).carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInl M L) := by
  rw [← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (orthogonalSumComm_carrierEquiv_inr L M))

/-- The first projection after the commutativity isometry is the second projection. -/
-- Not a `simp` lemma: the `simp` lemma `orthogonalSumFst_apply` unfolds its left-hand side.
theorem orthogonalSumFst_orthogonalSumComm_carrierEquiv (L : IntegralLattice V)
    (M : IntegralLattice W) (p : L.orthogonalSum M) :
    orthogonalSumFst M L ((orthogonalSumComm L M).carrierEquiv p) = orthogonalSumSnd L M p := by
  apply Subtype.ext
  simp

/-- The second projection after the commutativity isometry is the first projection. -/
-- Not a `simp` lemma: the `simp` lemma `orthogonalSumSnd_apply` unfolds its left-hand side.
theorem orthogonalSumSnd_orthogonalSumComm_carrierEquiv (L : IntegralLattice V)
    (M : IntegralLattice W) (p : L.orthogonalSum M) :
    orthogonalSumSnd M L ((orthogonalSumComm L M).carrierEquiv p) = orthogonalSumFst L M p := by
  apply Subtype.ext
  simp

/-- The inverse commutativity isometry swaps the factors in the opposite order. -/
@[simp]
theorem orthogonalSumComm_symm (L : IntegralLattice V) (M : IntegralLattice W) :
    (orthogonalSumComm L M).symm = orthogonalSumComm M L := by
  apply Isometry.ext
  intro p
  rw [Isometry.coe_symm, orthogonalSumComm_apply]
  simp only [orthogonalSumComm, LinearEquiv.symm_prodComm,
    LinearEquiv.prodComm_apply]
  rfl

/-- The commutativity isometry is natural with respect to isometries of both factors. -/
theorem orthogonalSumComm_naturality {L : IntegralLattice V} {M : IntegralLattice W}
    {L' : IntegralLattice X} {M' : IntegralLattice Y}
    (f : Isometry L L') (g : Isometry M M') :
    (f.orthogonalSum g).trans (orthogonalSumComm L' M') =
      (orthogonalSumComm L M).trans (g.orthogonalSum f) := by
  apply Isometry.ext
  intro p
  simp only [Isometry.trans_apply, Isometry.orthogonalSum_apply, orthogonalSumComm_apply]

/-- Orthogonal sum is associative up to the canonical reassociation lattice isometry. -/
def orthogonalSumAssoc (L : IntegralLattice V) (M : IntegralLattice W)
    (N : IntegralLattice U) :
    Isometry ((L.orthogonalSum M).orthogonalSum N)
      (L.orthogonalSum (M.orthogonalSum N)) where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.prodAssoc ℚ V W U
      map_app' := by
        intro p q
        simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply]
        exact (add_assoc _ _ _).symm }
  map_carrier := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    · intro hp
      exact ⟨((p.1, p.2.1), p.2.2), ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, rfl⟩

/-- The associativity isometry reassociates the three ambient components. -/
@[simp]
theorem orthogonalSumAssoc_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (N : IntegralLattice U) (p : (V × W) × U) :
    orthogonalSumAssoc L M N p = (p.1.1, (p.1.2, p.2)) :=
  (rfl)

/-- The inverse associativity isometry restores left-associated products. -/
@[simp]
theorem orthogonalSumAssoc_symm_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (N : IntegralLattice U) (p : V × (W × U)) :
    (orthogonalSumAssoc L M N).symm p = ((p.1, p.2.1), p.2.2) := by
  rw [Isometry.coe_symm]
  apply (LinearEquiv.symm_apply_eq _).2
  exact (orthogonalSumAssoc_apply L M N ((p.1, p.2.1), p.2.2)).symm

/-- The associativity isometry is natural with respect to isometries of all three factors. -/
theorem orthogonalSumAssoc_naturality {L : IntegralLattice V} {M : IntegralLattice W}
    {N : IntegralLattice U} {L' : IntegralLattice X} {M' : IntegralLattice Y}
    {N' : IntegralLattice Z} (f : Isometry L L') (g : Isometry M M')
    (h : Isometry N N') :
    ((f.orthogonalSum g).orthogonalSum h).trans (orthogonalSumAssoc L' M' N') =
      (orthogonalSumAssoc L M N).trans (f.orthogonalSum (g.orthogonalSum h)) := by
  apply Isometry.ext
  intro p
  simp only [Isometry.trans_apply, Isometry.orthogonalSum_apply, orthogonalSumAssoc_apply]

/-- The product of the isometry groups `O(L) × O(M)` acts componentwise on the orthogonal sum:
the group homomorphism `O(L) × O(M) →* O(L ⊕ M)`. -/
def orthogonalSumHom (L : IntegralLattice V) (M : IntegralLattice W) :
    Isometry L L × Isometry M M →* Isometry (L.orthogonalSum M) (L.orthogonalSum M) where
  toFun p := p.1.orthogonalSum p.2
  map_one' := by
    apply Isometry.ext
    intro p
    simp only [Prod.fst_one, Prod.snd_one, orthogonalSum_apply, Isometry.one_apply]
  map_mul' a b := by
    apply Isometry.ext
    intro p
    simp only [Prod.fst_mul, Prod.snd_mul, orthogonalSum_apply, Isometry.mul_apply]

/-- The embedding `O(L) × O(M) →* O(L ⊕ M)` sends a pair of isometries to their orthogonal sum. -/
@[simp]
theorem orthogonalSumHom_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (p : Isometry L L × Isometry M M) :
    orthogonalSumHom L M p = p.1.orthogonalSum p.2 := (rfl)

/-- The componentwise action of `O(L) × O(M)` on `L ⊕ M` is faithful: `O(L) × O(M)` is a
subgroup of `O(L ⊕ M)`. -/
theorem orthogonalSumHom_injective (L : IntegralLattice V) (M : IntegralLattice W) :
    Function.Injective (orthogonalSumHom L M) := by
  intro a b h
  refine Prod.ext (Isometry.ext fun x ↦ ?_) (Isometry.ext fun y ↦ ?_)
  · simpa only [orthogonalSumHom_apply, orthogonalSum_apply] using
      congrArg (fun e : Isometry (L.orthogonalSum M) (L.orthogonalSum M) ↦ (e (x, 0)).1) h
  · simpa only [orthogonalSumHom_apply, orthogonalSum_apply] using
      congrArg (fun e : Isometry (L.orthogonalSum M) (L.orthogonalSum M) ↦ (e (0, y)).2) h

/-- The obstruction to `O(L) × O(L) = O(L ⊕ L)`: when the ambient space `V` is nonzero (in
particular when `L` itself is nonzero), the factor swap is a self-isometry of `L ⊕ L` preserving
neither summand, so it is not in the image of `O(L) × O(L)`. -/
theorem orthogonalSumComm_notMem_range_orthogonalSumHom (L : IntegralLattice V) [Nontrivial V] :
    orthogonalSumComm L L ∉ (orthogonalSumHom L L).range := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h := congrArg (fun e : Isometry (L.orthogonalSum L) (L.orthogonalSum L) ↦ (e (x, 0)).2) hp
  simp only [orthogonalSumHom_apply, orthogonalSum_apply, map_zero, orthogonalSumComm_apply] at h
  exact hx h.symm

/-! ### Isometries preserving the summands -/

section Restrict

variable (φ : Isometry (L.orthogonalSum M) (L'.orthogonalSum M'))

/-- An isometry of orthogonal sums mapping the first summand into the first summand sends `a` to
the first inclusion of the first component of its image. -/
private theorem carrierEquiv_orthogonalSumInl_eq
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0) (a : L) :
    φ.carrierEquiv (orthogonalSumInl L M a) =
      orthogonalSumInl L' M'
        (orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInl L M a))) := by
  conv_lhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq L' M' (φ.carrierEquiv _), h₁ a, map_zero,
    add_zero]

/-- An isometry of orthogonal sums mapping the second summand into the second summand sends `b` to
the second inclusion of the second component of its image. -/
private theorem carrierEquiv_orthogonalSumInr_eq
    (h₂ : ∀ b, orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInr L M b)) = 0) (b : M) :
    φ.carrierEquiv (orthogonalSumInr L M b) =
      orthogonalSumInr L' M'
        (orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInr L M b))) := by
  conv_lhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq L' M' (φ.carrierEquiv _), h₂ b, map_zero,
    zero_add]

/-- The first block `L → L'` of an isometry of orthogonal sums preserving both summands, as a
carrier map. -/
private noncomputable def fstBlock : L →ₗ[ℤ] L' :=
  (orthogonalSumFst L' M').comp (φ.carrierEquiv.toLinearMap.comp (orthogonalSumInl L M))

private theorem fstBlock_apply (a : L) :
    fstBlock φ a = orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) := (rfl)

/-- The first block of an isometry preserving both summands is bijective. -/
private theorem bijective_fstBlock
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0)
    (h₂ : ∀ b, orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInr L M b)) = 0) :
    Function.Bijective (fstBlock φ) := by
  refine ⟨fun a b hab ↦ orthogonalSumInl_injective L M (φ.carrierEquiv.injective ?_), fun a' ↦ ?_⟩
  · rw [carrierEquiv_orthogonalSumInl_eq φ h₁, carrierEquiv_orthogonalSumInl_eq φ h₁ b]
    exact congrArg (orthogonalSumInl L' M') hab
  -- The preimage of `a'` is the first component of the preimage of its inclusion.
  obtain ⟨p, hp⟩ : ∃ p, φ.carrierEquiv p = orthogonalSumInl L' M' a' :=
    ⟨_, φ.carrierEquiv.apply_symm_apply _⟩
  refine ⟨orthogonalSumFst L M p, ?_⟩
  have h := congrArg (orthogonalSumFst L' M') hp
  rw [← orthogonalSumInl_fst_add_inr_snd_eq L M p] at h
  simpa only [fstBlock_apply, map_add, orthogonalSumFst_inl, h₂, add_zero] using h

/-- The first block of an isometry preserving both summands preserves the integral forms. -/
private theorem integralForm_fstBlock
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0) (x y : L) :
    L'.integralForm (fstBlock φ x) (fstBlock φ y) = L.integralForm x y := by
  have h := φ.carrierEquiv_map_integralForm (orthogonalSumInl L M x) (orthogonalSumInl L M y)
  rw [integralForm_orthogonalSum, integralForm_orthogonalSum, h₁, h₁] at h
  simpa [fstBlock_apply] using h

/-- The isometry `L → L'` induced by an isometry of orthogonal sums preserving both summands. -/
private noncomputable def fstIsometry
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0)
    (h₂ : ∀ b, orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInr L M b)) = 0) :
    Isometry L L' :=
  ofCarrierEquiv (LinearEquiv.ofBijective (fstBlock φ) (bijective_fstBlock φ h₁ h₂))
    fun x y ↦ by simpa only [LinearEquiv.ofBijective_apply] using integralForm_fstBlock φ h₁ x y

private theorem carrierEquiv_fstIsometry
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0)
    (h₂ : ∀ b, orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInr L M b)) = 0) (a : L) :
    (fstIsometry φ h₁ h₂).carrierEquiv a = fstBlock φ a := by
  rw [fstIsometry, carrierEquiv_ofCarrierEquiv, LinearEquiv.ofBijective_apply]

/-- **An isometry of orthogonal sums preserving the summands is an orthogonal sum of isometries.**
If an isometry `φ : L ⊕ M → L' ⊕ M'` maps `L` into `L'` and `M` into `M'`, then `φ = f ⊕ g` for
isometries `f : L → L'` and `g : M → M'`. -/
theorem exists_eq_orthogonalSum
    (h₁ : ∀ a, orthogonalSumSnd L' M' (φ.carrierEquiv (orthogonalSumInl L M a)) = 0)
    (h₂ : ∀ b, orthogonalSumFst L' M' (φ.carrierEquiv (orthogonalSumInr L M b)) = 0) :
    ∃ (f : Isometry L L') (g : Isometry M M'), φ = f.orthogonalSum g := by
  -- The second block is the first block of `φ` conjugated by the two exchanges.
  set ψ := (orthogonalSumComm M L).trans (φ.trans (orthogonalSumComm L' M'))
  have hψ (b : M) : ψ.carrierEquiv (orthogonalSumInl M L b) =
      (orthogonalSumComm L' M').carrierEquiv (φ.carrierEquiv (orthogonalSumInr L M b)) := by
    simp only [ψ, carrierEquiv_trans, LinearEquiv.trans_apply,
      orthogonalSumComm_carrierEquiv_inl]
  have hψ' (a : L) : ψ.carrierEquiv (orthogonalSumInr M L a) =
      (orthogonalSumComm L' M').carrierEquiv (φ.carrierEquiv (orthogonalSumInl L M a)) := by
    simp only [ψ, carrierEquiv_trans, LinearEquiv.trans_apply,
      orthogonalSumComm_carrierEquiv_inr]
  have h₁' (b : M) : orthogonalSumSnd M' L' (ψ.carrierEquiv (orthogonalSumInl M L b)) = 0 := by
    rw [hψ, orthogonalSumSnd_orthogonalSumComm_carrierEquiv, h₂]
  have h₂' (a : L) : orthogonalSumFst M' L' (ψ.carrierEquiv (orthogonalSumInr M L a)) = 0 := by
    rw [hψ', orthogonalSumFst_orthogonalSumComm_carrierEquiv, h₁]
  refine ⟨fstIsometry φ h₁ h₂, fstIsometry ψ h₁' h₂',
    carrierEquiv_injective (LinearEquiv.ext fun p ↦ ?_)⟩
  rw [← orthogonalSumInl_fst_add_inr_snd_eq L M p]
  simp only [map_add, orthogonalSum_carrierEquiv_inl, orthogonalSum_carrierEquiv_inr,
    carrierEquiv_fstIsometry, fstBlock_apply, hψ, orthogonalSumFst_orthogonalSumComm_carrierEquiv,
    ← carrierEquiv_orthogonalSumInl_eq φ h₁, ← carrierEquiv_orthogonalSumInr_eq φ h₂]

/-- **An isometry of orthogonal sums mapping the summands into the summands is an orthogonal sum of
isometries.** If an isometry `φ : L ⊕ M → L' ⊕ M'` maps the copy of `L` into the copy of `L'` and
the copy of `M` into the copy of `M'`, then `φ = f ⊕ g` for isometries `f : L → L'` and
`g : M → M'`. -/
theorem exists_eq_orthogonalSum_of_map_range_le
    (hA : (LinearMap.range (orthogonalSumInl L M)).map φ.carrierEquiv.toLinearMap ≤
      LinearMap.range (orthogonalSumInl L' M'))
    (hC : (LinearMap.range (orthogonalSumInr L M)).map φ.carrierEquiv.toLinearMap ≤
      LinearMap.range (orthogonalSumInr L' M')) :
    ∃ (f : Isometry L L') (g : Isometry M M'), φ = f.orthogonalSum g := by
  refine φ.exists_eq_orthogonalSum (fun a ↦ ?_) (fun b ↦ ?_)
  · obtain ⟨a', ha'⟩ : φ.carrierEquiv (orthogonalSumInl L M a) ∈
        LinearMap.range (orthogonalSumInl L' M') :=
      hA (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ a))
    rw [← ha', orthogonalSumSnd_inl]
  · obtain ⟨b', hb'⟩ : φ.carrierEquiv (orthogonalSumInr L M b) ∈
        LinearMap.range (orthogonalSumInr L' M') :=
      hC (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ b))
    rw [← hb', orthogonalSumFst_inr]

end Restrict

end Isometry

end Isometry

end TauCeti.IntegralLattice
