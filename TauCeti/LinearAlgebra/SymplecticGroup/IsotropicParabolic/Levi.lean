/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.LinearAlgebra.SymplecticGroup.IsotropicParabolic.Basic
import TauCeti.Data.Matrix.Block

/-!
# The Levi decomposition of an isotropic parabolic as a semidirect product

Keep the notation of `TauCeti.LinearAlgebra.SymplecticGroup.IsotropicParabolic.Basic`: coordinates
`ι ⊕ κ ⊕ ι`, the Gram matrix `Ω = [[0, 0, 1], [0, J₀, 0], [-1, 0, 0]]` and the stabilizer `P` of
the isotropic block `U = R^ι`. Write `Sp(J₀)` for the group of units of the monoid
`Matrix.isometryMatrices J₀` of matrices `D` with `Dᵀ J₀ D = J₀`.

The diagonal blocks `(A, D)` of the elements of `P`, in positions `(1, 1)` and `(2, 2)`, are
multiplicative, because `P` consists of block upper triangular matrices. On the group of units
of `P` they give the **Levi projection**

`P → GL_ι(R) × Sp(J₀)`,  `g ↦ (A, D)`

(`TauCeti.IsotropicParabolic.leviProjection`), split by the block diagonal Levi matrices
`(A, D) ↦ l(A, D) = diag(A, D, A⁻ᵀ)` (`TauCeti.IsotropicParabolic.leviSection`). Its kernel
`TauCeti.IsotropicParabolic.unipotentSubgroup` consists exactly of the unipotent matrices
`u(Y, Z)` (`TauCeti.IsotropicParabolic.mem_unipotentSubgroup_iff`). Mathlib's theorem on split
group extensions then gives the Levi decomposition as a semidirect product

`U_P ⋊ (GL_ι(R) × Sp(J₀)) ≃* P`

(`TauCeti.IsotropicParabolic.leviDecompositionMulEquiv`), where the Levi factor acts on the
unipotent matrices by `(A, D) · u(Y, Z) = u(D Y Aᵀ, A Z Aᵀ)`
(`TauCeti.IsotropicParabolic.coe_leviConjugation_apply_eq_unipotent`). For `J₀` alternating with
`J₀ᵀ = -J₀`, for instance the standard symplectic form, and of non-zero-divisor determinant, every
element of `P` is a unit (`TauCeti.IsotropicParabolic.isUnit_of_isRegular_det`), so this describes
the whole stabilizer. As in the companion file, no division by `2` occurs, so all of this holds in
characteristic `2`.

## Main definitions

* `TauCeti.IsotropicParabolic.leviPart`: the multiplicative diagonal blocks `(A, D)` of the
  stabilizer monoid.
* `TauCeti.IsotropicParabolic.leviProjection` and `TauCeti.IsotropicParabolic.leviSection`: the
  split projection of the group of units of the stabilizer onto `GL_ι(R) × Sp(J₀)`.
* `TauCeti.IsotropicParabolic.unipotentSubgroup`: its kernel.
* `TauCeti.IsotropicParabolic.leviGroupExtension` and
  `TauCeti.IsotropicParabolic.leviGroupExtensionSplitting`: the split extension
  `1 → U_P → P → GL_ι(R) × Sp(J₀) → 1`.
* `TauCeti.IsotropicParabolic.leviConjugation`: the conjugation action of the Levi factor on the
  kernel.
* `TauCeti.IsotropicParabolic.leviDecompositionMulEquiv`: the semidirect-product decomposition.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

open Matrix

namespace TauCeti.IsotropicParabolic

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {J₀ : Matrix κ κ R}

/-! ### The diagonal blocks of the stabilizer monoid -/

/-- The middle diagonal block of a product of elements of the stabilizer is the product of their
middle diagonal blocks. -/
private theorem toBlocks₂₂_toBlocks₁₁_mul {g h : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R}
    (hg : g ∈ stabilizer ι J₀) (hh : h ∈ stabilizer ι J₀) :
    (g * h).toBlocks₂₂.toBlocks₁₁ = g.toBlocks₂₂.toBlocks₁₁ * h.toBlocks₂₂.toBlocks₁₁ := by
  rw [toBlocks₂₂_mul, (mem_stabilizer_iff.1 hg).2, Matrix.zero_mul, zero_add,
    toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero (toBlocks₂₁_toBlocks₂₂_eq_zero hh)]

variable (ι J₀) in
/-- The diagonal blocks `(A, D)` of an element of the stabilizer, in positions `(1, 1)` and
`(2, 2)`. They are multiplicative because the elements of the stabilizer are block upper
triangular, and `D` preserves `J₀`
(`TauCeti.IsotropicParabolic.toBlocks₂₂_toBlocks₁₁_mem_isometryMatrices`). -/
def leviPart : stabilizer ι J₀ →* Matrix ι ι R × isometryMatrices J₀ where
  toFun g := ((g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₁₁,
    ⟨(g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₂₂.toBlocks₁₁,
      toBlocks₂₂_toBlocks₁₁_mem_isometryMatrices g.property⟩)
  map_one' := by ext <;> simp
  map_mul' g h := Prod.ext
    (toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero (mem_stabilizer_iff.1 h.property).2)
    (Subtype.ext (toBlocks₂₂_toBlocks₁₁_mul g.property h.property))

/-- The first component of `TauCeti.IsotropicParabolic.leviPart` is the block in position
`(1, 1)`. -/
@[simp]
theorem leviPart_apply_fst (g : stabilizer ι J₀) :
    (leviPart ι J₀ g).1 = (g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₁₁ :=
  (rfl)

/-- The second component of `TauCeti.IsotropicParabolic.leviPart` is the block in position
`(2, 2)`. -/
@[simp]
theorem coe_leviPart_apply_snd (g : stabilizer ι J₀) :
    ((leviPart ι J₀ g).2 : Matrix κ κ R) =
      (g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₂₂.toBlocks₁₁ :=
  (rfl)

/-! ### The Levi projection and its section -/

variable (ι J₀) in
/-- **The Levi projection** `P → GL_ι(R) × Sp(J₀)` of the group of units of the stabilizer,
sending an element to its diagonal blocks `(A, D)` in positions `(1, 1)` and `(2, 2)`. -/
noncomputable def leviProjection : (stabilizer ι J₀)ˣ →* GL ι R × (isometryMatrices J₀)ˣ :=
  MulEquiv.prodUnits.toMonoidHom.comp (Units.map (leviPart ι J₀))

/-- The `GL_ι(R)` component of the Levi projection is the block in position `(1, 1)`. -/
@[simp]
theorem coe_leviProjection_apply_fst (g : (stabilizer ι J₀)ˣ) :
    ((leviProjection ι J₀ g).1 : Matrix ι ι R) =
      ((g : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₁₁ :=
  (rfl)

/-- The `Sp(J₀)` component of the Levi projection is the block in position `(2, 2)`. -/
@[simp]
theorem coe_leviProjection_apply_snd (g : (stabilizer ι J₀)ˣ) :
    (((leviProjection ι J₀ g).2 : isometryMatrices J₀) : Matrix κ κ R) =
      ((g : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₂₂.toBlocks₁₁ :=
  (rfl)

/-- An element lies in the kernel of the Levi projection exactly when its diagonal blocks in
positions `(1, 1)` and `(2, 2)` are identity matrices. -/
theorem leviProjection_eq_one_iff {g : (stabilizer ι J₀)ˣ} :
    leviProjection ι J₀ g = 1 ↔
      ((g : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₁₁ = 1 ∧
        ((g : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).toBlocks₂₂.toBlocks₁₁ = 1 := by
  simp only [Prod.ext_iff, Units.ext_iff, Subtype.ext_iff, coe_leviProjection_apply_fst,
    coe_leviProjection_apply_snd, Prod.fst_one, Prod.snd_one, Units.val_one, OneMemClass.coe_one]

/-- The matrices of an invertible element of `Sp(J₀)` and of its inverse multiply to `1`. -/
private theorem coe_mul_coe_inv (D : (isometryMatrices J₀)ˣ) :
    ((D : isometryMatrices J₀) : Matrix κ κ R) *
      (((D⁻¹ : (isometryMatrices J₀)ˣ) : isometryMatrices J₀) : Matrix κ κ R) = 1 := by
  rw [← Submonoid.coe_mul, Units.mul_inv, OneMemClass.coe_one]

/-- A Levi matrix `l(A, D)` with `D` invertible in `Sp(J₀)`, as a unit of the stabilizer. -/
private noncomputable def leviUnit (x : GL ι R × (isometryMatrices J₀)ˣ) :
    (stabilizer ι J₀)ˣ where
  val := ⟨levi x.1 ((x.2 : isometryMatrices J₀) : Matrix κ κ R),
    levi_mem_stabilizer_iff.2 (mem_isometryMatrices.1 (x.2 : isometryMatrices J₀).property)⟩
  inv := ⟨levi x.1⁻¹ (((x.2⁻¹ : (isometryMatrices J₀)ˣ) : isometryMatrices J₀) : Matrix κ κ R),
    levi_mem_stabilizer_iff.2
      (mem_isometryMatrices.1 ((x.2⁻¹ : (isometryMatrices J₀)ˣ) : isometryMatrices J₀).property)⟩
  val_inv := Subtype.ext <| by
    simp only [Submonoid.mk_mul_mk, levi_mul_levi, mul_inv_cancel, coe_mul_coe_inv, levi_one_one,
      OneMemClass.coe_one]
  inv_val := Subtype.ext <| by
    simpa only [Submonoid.mk_mul_mk, levi_mul_levi, inv_mul_cancel, inv_inv, levi_one_one,
      OneMemClass.coe_one] using congrArg (levi (1 : GL ι R)) (coe_mul_coe_inv x.2⁻¹)

variable (ι J₀) in
/-- **The Levi section** `GL_ι(R) × Sp(J₀) → P`, `(A, D) ↦ l(A, D) = diag(A, D, A⁻ᵀ)`, a right
inverse of `TauCeti.IsotropicParabolic.leviProjection`
(`TauCeti.IsotropicParabolic.leviProjection_leviSection`). -/
noncomputable def leviSection : GL ι R × (isometryMatrices J₀)ˣ →* (stabilizer ι J₀)ˣ where
  toFun := leviUnit
  map_one' := Units.ext <| Subtype.ext <| by simp [leviUnit]
  map_mul' x y := Units.ext <| Subtype.ext <| by simp [leviUnit]

/-- The Levi section sends `(A, D)` to the Levi matrix `l(A, D)`. -/
@[simp]
theorem coe_leviSection_apply (x : GL ι R × (isometryMatrices J₀)ˣ) :
    ((leviSection ι J₀ x : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R) =
      levi x.1 ((x.2 : isometryMatrices J₀) : Matrix κ κ R) :=
  (rfl)

/-- The Levi section is a right inverse of the Levi projection: the diagonal blocks of `l(A, D)`
are `A` and `D`. -/
@[simp]
theorem leviProjection_leviSection (x : GL ι R × (isometryMatrices J₀)ˣ) :
    leviProjection ι J₀ (leviSection ι J₀ x) = x := by
  refine Prod.ext (Units.ext ?_) (Units.ext (Subtype.ext ?_))
  · rw [coe_leviProjection_apply_fst, coe_leviSection_apply, levi_def, toBlocks_fromBlocks₁₁]
  · rw [coe_leviProjection_apply_snd, coe_leviSection_apply, levi_def, toBlocks_fromBlocks₂₂,
      toBlocks_fromBlocks₁₁]

/-- The Levi projection is surjective. -/
theorem leviProjection_surjective : Function.Surjective (leviProjection ι J₀) :=
  fun x ↦ ⟨leviSection ι J₀ x, leviProjection_leviSection x⟩

/-! ### The unipotent kernel -/

variable (ι J₀) in
/-- The kernel of the Levi projection. Its elements are exactly the unipotent matrices `u(Y, Z)`
(`TauCeti.IsotropicParabolic.mem_unipotentSubgroup_iff`). -/
noncomputable def unipotentSubgroup : Subgroup (stabilizer ι J₀)ˣ :=
  (leviProjection ι J₀).ker

/-- `TauCeti.IsotropicParabolic.unipotentSubgroup` is the kernel of the Levi projection, by
definition. -/
theorem unipotentSubgroup_def : unipotentSubgroup ι J₀ = (leviProjection ι J₀).ker :=
  (rfl)

/-- **The unipotent kernel.** A unit of the stabilizer lies in the kernel of the Levi projection
exactly when it is a unipotent matrix `u(Y, Z)`. -/
theorem mem_unipotentSubgroup_iff {g : (stabilizer ι J₀)ˣ} :
    g ∈ unipotentSubgroup ι J₀ ↔ ∃ (Y : Matrix κ ι R) (Z : Matrix ι ι R),
      unipotent J₀ Y Z = ((g : stabilizer ι J₀) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R) := by
  rw [unipotentSubgroup_def, MonoidHom.mem_ker, leviProjection_eq_one_iff]
  constructor
  · rintro ⟨hA, hD⟩
    have h := unipotent_mul_levi_eq (g : stabilizer ι J₀).property 1 (by rw [hA, Units.val_one])
    rw [hD, levi_one_one, Matrix.mul_one] at h
    exact ⟨_, _, h⟩
  · rintro ⟨Y, Z, h⟩
    simp [← h, unipotent_def]

/-! ### The split extension and the Levi decomposition -/

variable (ι J₀) in
/-- The group of units of the stabilizer is an extension of `GL_ι(R) × Sp(J₀)` by the unipotent
kernel: `1 → U_P → P → GL_ι(R) × Sp(J₀) → 1`. -/
noncomputable def leviGroupExtension :
    GroupExtension (unipotentSubgroup ι J₀) (stabilizer ι J₀)ˣ
      (GL ι R × (isometryMatrices J₀)ˣ) where
  inl := (unipotentSubgroup ι J₀).subtype
  rightHom := leviProjection ι J₀
  inl_injective := (unipotentSubgroup ι J₀).subtype_injective
  range_inl_eq_ker_rightHom := (unipotentSubgroup ι J₀).range_subtype
  rightHom_surjective := leviProjection_surjective

/-- The kernel inclusion of the Levi extension is the subgroup inclusion. -/
@[simp]
theorem leviGroupExtension_inl_apply (u : unipotentSubgroup ι J₀) :
    (leviGroupExtension ι J₀).inl u = u :=
  (rfl)

/-- The projection of the Levi extension is the Levi projection. -/
@[simp]
theorem leviGroupExtension_rightHom_apply (g : (stabilizer ι J₀)ˣ) :
    (leviGroupExtension ι J₀).rightHom g = leviProjection ι J₀ g :=
  (rfl)

variable (ι J₀) in
/-- The Levi section splits the Levi extension. -/
noncomputable def leviGroupExtensionSplitting : (leviGroupExtension ι J₀).Splitting where
  __ := leviSection ι J₀
  rightInverse_rightHom := leviProjection_leviSection

/-- The splitting of the Levi extension is the Levi section. -/
@[simp]
theorem leviGroupExtensionSplitting_apply (x : GL ι R × (isometryMatrices J₀)ˣ) :
    leviGroupExtensionSplitting ι J₀ x = leviSection ι J₀ x :=
  (rfl)

variable (ι J₀) in
/-- The action of the Levi factor `GL_ι(R) × Sp(J₀)` on the unipotent kernel by conjugation
through the Levi section. -/
noncomputable def leviConjugation :
    GL ι R × (isometryMatrices J₀)ˣ →* MulAut (unipotentSubgroup ι J₀) :=
  (leviGroupExtensionSplitting ι J₀).conjAct

/-- The Levi action is conjugation by the Levi matrices. -/
@[simp]
theorem coe_leviConjugation_apply (x : GL ι R × (isometryMatrices J₀)ˣ)
    (u : unipotentSubgroup ι J₀) :
    (leviConjugation ι J₀ x u : (stabilizer ι J₀)ˣ) =
      leviSection ι J₀ x * u * (leviSection ι J₀ x)⁻¹ :=
  (leviGroupExtension ι J₀).inl_conjAct_comm

/-- **The Levi action in coordinates**: `(A, D)` acts on the unipotent matrices by
`u(Y, Z) ↦ u(D Y Aᵀ, A Z Aᵀ)`. -/
theorem coe_leviConjugation_apply_eq_unipotent (x : GL ι R × (isometryMatrices J₀)ˣ)
    {u : unipotentSubgroup ι J₀} {Y : Matrix κ ι R} {Z : Matrix ι ι R}
    (hu : unipotent J₀ Y Z = (((u : (stabilizer ι J₀)ˣ) : stabilizer ι J₀) :
      Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R)) :
    (((leviConjugation ι J₀ x u : (stabilizer ι J₀)ˣ) : stabilizer ι J₀) :
        Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R) =
      unipotent J₀ (((x.2 : isometryMatrices J₀) : Matrix κ κ R) * Y * (x.1 : Matrix ι ι R)ᵀ)
        (x.1 * Z * (x.1 : Matrix ι ι R)ᵀ) := by
  have hD : ((x.2 : isometryMatrices J₀) : Matrix κ κ R)ᵀ * J₀ *
      ((x.2 : isometryMatrices J₀) : Matrix κ κ R) = J₀ :=
    mem_isometryMatrices.1 (x.2 : isometryMatrices J₀).property
  have hinv : ((((leviSection ι J₀ x)⁻¹ : (stabilizer ι J₀)ˣ) : stabilizer ι J₀) :
        Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R) =
      levi x.1⁻¹ (((x.2⁻¹ : (isometryMatrices J₀)ˣ) : isometryMatrices J₀) : Matrix κ κ R) := by
    rw [← map_inv, coe_leviSection_apply, Prod.fst_inv, Prod.snd_inv]
  -- `l(A, D) u(Y, Z) l(A, D)⁻¹ = u(D Y Aᵀ, A Z Aᵀ) l(A, D) l(A⁻¹, D⁻¹)`; the Levi factors cancel
  rw [coe_leviConjugation_apply, Units.val_mul, Units.val_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, hinv, coe_leviSection_apply, ← hu, levi_mul_unipotent hD]
  simp [Matrix.mul_assoc, coe_mul_coe_inv]

variable (ι J₀) in
/-- **The Levi decomposition of the isotropic parabolic.** The group of units of the stabilizer of
the isotropic subspace is the semidirect product of the unipotent kernel and the Levi factor
`GL_ι(R) × Sp(J₀)`. -/
noncomputable def leviDecompositionMulEquiv :
    unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ) ≃*
      (stabilizer ι J₀)ˣ :=
  (leviGroupExtensionSplitting ι J₀).semidirectProductMulEquiv

/-- The Levi decomposition sends `(u, x)` to the product of `u` and the Levi matrix of `x`. -/
@[simp]
theorem leviDecompositionMulEquiv_apply
    (x : unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ)) :
    leviDecompositionMulEquiv ι J₀ x = x.left * leviSection ι J₀ x.right :=
  (rfl)

/-- The Levi coordinate of an element is its Levi projection. -/
@[simp]
theorem leviDecompositionMulEquiv_symm_apply_right (g : (stabilizer ι J₀)ˣ) :
    ((leviDecompositionMulEquiv ι J₀).symm g).right = leviProjection ι J₀ g :=
  (rfl)

/-- The unipotent coordinate of an element `g` is `g · l(A, D)⁻¹`, where `(A, D)` is the Levi
projection of `g`. -/
@[simp]
theorem coe_leviDecompositionMulEquiv_symm_apply_left (g : (stabilizer ι J₀)ˣ) :
    (((leviDecompositionMulEquiv ι J₀).symm g).left : (stabilizer ι J₀)ˣ) =
      g * (leviSection ι J₀ (leviProjection ι J₀ g))⁻¹ := by
  have h := (leviDecompositionMulEquiv ι J₀).apply_symm_apply g
  rw [leviDecompositionMulEquiv_apply, leviDecompositionMulEquiv_symm_apply_right] at h
  exact eq_mul_inv_iff_mul_eq.2 h

/-! ### Every element of the stabilizer is a unit -/

/-- If `J₀ᵀ = -J₀` and the determinant of `J₀` is a non-zero-divisor, as for the standard
symplectic form, every element of the stabilizer is invertible in it. So the stabilizer monoid is
a group, and `TauCeti.IsotropicParabolic.leviDecompositionMulEquiv` describes all of it. -/
theorem isUnit_of_isRegular_det (hJ₀ : J₀ᵀ = -J₀) (hdet : IsRegular J₀.det)
    (g : stabilizer ι J₀) : IsUnit g := by
  obtain ⟨Y, Z, A, D, hYZ, hD, hg⟩ :=
    (mem_stabilizer_iff_exists_unipotent_mul_levi hJ₀).1 g.property
  have hYZ' : -Zᵀ - (-Zᵀ)ᵀ = (-Y)ᵀ * J₀ * -Y := by
    simp only [transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← hYZ]
    abel
  have hu : IsUnit (⟨unipotent J₀ Y Z, (unipotent_mem_stabilizer_iff hJ₀).2 hYZ⟩ :
      stabilizer ι J₀) :=
    isUnit_iff_exists.2 ⟨⟨unipotent J₀ (-Y) (-Zᵀ), (unipotent_mem_stabilizer_iff hJ₀).2 hYZ'⟩,
      Subtype.ext (unipotent_mul_unipotent_neg_transpose hYZ),
      Subtype.ext (unipotent_neg_transpose_mul_unipotent hYZ)⟩
  obtain ⟨D', hD'⟩ := isUnit_isometryMatrices_of_isRegular_det hdet ⟨D, mem_isometryMatrices.2 hD⟩
  have hl : (leviSection ι J₀ (A, D') : stabilizer ι J₀) =
      ⟨levi A D, levi_mem_stabilizer_iff.2 hD⟩ :=
    Subtype.ext (by rw [coe_leviSection_apply, hD'])
  have : g = ⟨unipotent J₀ Y Z, (unipotent_mem_stabilizer_iff hJ₀).2 hYZ⟩ *
      (leviSection ι J₀ (A, D') : stabilizer ι J₀) := by
    rw [hl]
    exact Subtype.ext hg.symm
  rw [this]
  exact hu.mul (Units.isUnit _)

end TauCeti.IsotropicParabolic
