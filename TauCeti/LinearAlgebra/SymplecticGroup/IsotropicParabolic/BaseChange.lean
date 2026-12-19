/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticGroup.IsotropicParabolic.Levi
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic

/-!
# Base change of the Levi decomposition of an isotropic parabolic

Keep the notation of `TauCeti.LinearAlgebra.SymplecticGroup.IsotropicParabolic.Basic` and
`TauCeti.LinearAlgebra.SymplecticGroup.IsotropicParabolic.Levi`: coordinates `ι ⊕ κ ⊕ ι`, the Gram
matrix `Ω = [[0, 0, 1], [0, J₀, 0], [-1, 0, 0]]`, the stabilizer `P` of the isotropic block, the
Levi matrices `l(A, D)`, the unipotent matrices `u(Y, Z)` and the Levi decomposition
`U_P ⋊ (GL_ι(R) × Sp(J₀)) ≃* P`.

Every one of these constructions is given by polynomial formulas in the matrix entries, with no
division, so it commutes with applying a ring homomorphism `f : R →+* S` to the entries. This file
records that compatibility: `f` carries `Ω`, `l(A, D)`, `u(Y, Z)` and the strictly upper triangular
base point `Z₀` of `Yᵀ J₀ Y` to the same constructions for `J₀.map f`
(`TauCeti.IsotropicParabolic.form_map`, `TauCeti.IsotropicParabolic.levi_map`,
`TauCeti.IsotropicParabolic.unipotent_map`, `TauCeti.IsotropicParabolic.unipotentBase_map`). It
maps the stabilizer of `J₀` into the stabilizer of `J₀.map f`
(`TauCeti.IsotropicParabolic.stabilizerMap`) and the unipotent kernel into the unipotent kernel
(`TauCeti.IsotropicParabolic.unipotentSubgroupMap`), and it commutes with the Levi projection and
its section, with the conjugation action of the Levi factor on the unipotent kernel, with the
semidirect-product decomposition and with the affine coordinates `(Y, Z - Z₀)` of the unipotent
part. Thus the Levi decomposition is natural in the ring of coefficients. Extension of scalars
along a field extension `K → L` is the case `f = algebraMap K L`.

## Main definitions

* `TauCeti.IsotropicParabolic.stabilizerMap f`: the stabilizer of `J₀` maps to the stabilizer of
  `J₀.map f`.
* `TauCeti.IsotropicParabolic.leviFactorMap f`: the induced map of Levi factors
  `GL_ι(R) × Sp(J₀) → GL_ι(S) × Sp(J₀.map f)`.
* `TauCeti.IsotropicParabolic.unipotentSubgroupMap f`: the induced map of unipotent kernels.

## Main results

* `TauCeti.IsotropicParabolic.leviProjection_unitsMap_stabilizerMap` and
  `TauCeti.IsotropicParabolic.leviSection_leviFactorMap`: the Levi projection and its section
  commute with base change.
* `TauCeti.IsotropicParabolic.unipotentSubgroupMap_leviConjugation`: base change is equivariant
  for the conjugation action of the Levi factor.
* `TauCeti.IsotropicParabolic.unitsMap_stabilizerMap_leviDecompositionMulEquiv`: **the Levi
  decomposition commutes with base change**.
* `TauCeti.IsotropicParabolic.unipotentEquiv_map`: the affine coordinates of the unipotent part
  commute with base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

open Matrix

namespace TauCeti.IsotropicParabolic

variable {R S ι κ : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-! ### The block matrices -/

/-- Base change of the Gram matrix `Ω`. -/
@[simp]
theorem form_map [DecidableEq ι] (J₀ : Matrix κ κ R) :
    (form ι J₀).map f = form ι (J₀.map f) := by
  simp [form_def, fromBlocks_map, fromCols_map, fromRows_map, Matrix.map_neg _ (map_neg f)]

/-- Base change of the unipotent matrix `u(Y, Z)`. -/
@[simp]
theorem unipotent_map [DecidableEq ι] [Fintype κ] [DecidableEq κ] (J₀ : Matrix κ κ R)
    (Y : Matrix κ ι R) (Z : Matrix ι ι R) :
    (unipotent J₀ Y Z).map f = unipotent (J₀.map f) (Y.map f) (Z.map f) := by
  simp [unipotent_def, fromBlocks_map, fromCols_map, ← transpose_map, ← Matrix.map_mul]

/-- Base change of the Levi matrix `l(A, D)`. -/
@[simp]
theorem levi_map [Fintype ι] [DecidableEq ι] (A : GL ι R) (D : Matrix κ κ R) :
    (levi A D).map f = levi (GeneralLinearGroup.map f A) (D.map f) := by
  have hinv : ((A : Matrix ι ι R).map f)⁻¹ = ((A : Matrix ι ι R)⁻¹).map f :=
    inv_eq_left_inv (GeneralLinearGroup.coe_map_inv_mul_map f A)
  simp [levi_def, fromBlocks_map, transpose_map, hinv]

/-- Base change of the strictly upper triangular part `Z₀` of `Yᵀ J₀ Y`. -/
@[simp]
theorem unipotentBase_map [LinearOrder ι] [Fintype κ] (J₀ : Matrix κ κ R) (Y : Matrix κ ι R) :
    (unipotentBase J₀ Y).map f = unipotentBase (J₀.map f) (Y.map f) := by
  ext i j
  simp only [map_apply, unipotentBase_apply]
  split_ifs <;> simp [← transpose_map, ← Matrix.map_mul]

/-- Base change preserves the relation `Z - Zᵀ = Yᵀ J₀ Y` between the coordinates of a unipotent
matrix `u(Y, Z)`. -/
theorem map_sub_transpose_map [Fintype κ] {J₀ : Matrix κ κ R} {Y : Matrix κ ι R}
    {Z : Matrix ι ι R} (hYZ : Z - Zᵀ = Yᵀ * J₀ * Y) :
    Z.map f - (Z.map f)ᵀ = (Y.map f)ᵀ * J₀.map f * Y.map f := by
  simpa [← transpose_map, ← Matrix.map_mul, Matrix.map_sub] using congrArg (Matrix.map · f) hYZ

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {J₀ : Matrix κ κ R}

/-! ### The stabilizer -/

/-- Base change carries the stabilizer of `J₀` into the stabilizer of `J₀.map f`. -/
theorem map_mem_stabilizer_map {g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R} (hg : g ∈ stabilizer ι J₀) :
    g.map f ∈ stabilizer ι (J₀.map f) := by
  rw [mem_stabilizer_iff] at hg ⊢
  refine ⟨form_map (ι := ι) f J₀ ▸ map_mem_isometryMatrices_map f hg.1, ?_⟩
  ext i j
  simpa [toBlocks₂₁] using congrArg f (congrFun (congrFun hg.2 i) j)

/-- Base change along `f`, as a monoid homomorphism from the stabilizer of `J₀` to the stabilizer
of `J₀.map f`. -/
def stabilizerMap : stabilizer ι J₀ →* stabilizer ι (J₀.map f) where
  toFun g := ⟨(g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).map f, map_mem_stabilizer_map f g.property⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero f) (map_one f))
  map_mul' _ _ := Subtype.ext (Matrix.map_mul (f := f))

/-- `TauCeti.IsotropicParabolic.stabilizerMap f` applies `f` to the entries. -/
@[simp]
theorem coe_stabilizerMap_apply (g : stabilizer ι J₀) :
    (stabilizerMap f g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) S) =
      (g : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) R).map f :=
  (rfl)

/-- The diagonal blocks of the stabilizer commute with base change. -/
@[simp]
theorem leviPart_stabilizerMap (g : stabilizer ι J₀) :
    leviPart ι (J₀.map f) (stabilizerMap f g) =
      ((leviPart ι J₀ g).1.map f, isometryMatricesMap f (leviPart ι J₀ g).2) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> ext <;> simp [toBlocks₁₁, toBlocks₂₂]

/-! ### The Levi factor -/

/-- Base change along `f` of the Levi factor `GL_ι(R) × Sp(J₀)`. -/
noncomputable def leviFactorMap :
    GL ι R × (isometryMatrices J₀)ˣ →* GL ι S × (isometryMatrices (J₀.map f))ˣ :=
  (GeneralLinearGroup.map f).prodMap (Units.map (isometryMatricesMap f))

/-- `TauCeti.IsotropicParabolic.leviFactorMap f` applies `f` to both components. -/
theorem leviFactorMap_apply (x : GL ι R × (isometryMatrices J₀)ˣ) :
    leviFactorMap f x = (GeneralLinearGroup.map f x.1, Units.map (isometryMatricesMap f) x.2) :=
  (rfl)

/-- The `GL_ι` component of `TauCeti.IsotropicParabolic.leviFactorMap f` applies `f` to the
entries. -/
@[simp]
theorem leviFactorMap_apply_fst (x : GL ι R × (isometryMatrices J₀)ˣ) :
    (leviFactorMap f x).1 = GeneralLinearGroup.map f x.1 :=
  (rfl)

/-- The `Sp(J₀)` component of `TauCeti.IsotropicParabolic.leviFactorMap f` applies `f` to the
entries. -/
@[simp]
theorem leviFactorMap_apply_snd (x : GL ι R × (isometryMatrices J₀)ˣ) :
    (leviFactorMap f x).2 = Units.map (isometryMatricesMap f) x.2 :=
  (rfl)

/-- **The Levi projection commutes with base change.** -/
@[simp]
theorem leviProjection_unitsMap_stabilizerMap (g : (stabilizer ι J₀)ˣ) :
    leviProjection ι (J₀.map f) (Units.map (stabilizerMap f) g) =
      leviFactorMap f (leviProjection ι J₀ g) := by
  refine Prod.ext (Units.ext ?_) (Units.ext (Subtype.ext ?_)) <;> ext <;>
    simp [toBlocks₁₁, toBlocks₂₂]

/-- **The Levi section commutes with base change.** -/
@[simp]
theorem leviSection_leviFactorMap (x : GL ι R × (isometryMatrices J₀)ˣ) :
    leviSection ι (J₀.map f) (leviFactorMap f x) =
      Units.map (stabilizerMap f) (leviSection ι J₀ x) :=
  Units.ext <| Subtype.ext <| by simp [levi_map]

/-! ### The unipotent kernel -/

/-- Base change along `f` maps the unipotent kernel of `J₀` to the unipotent kernel of
`J₀.map f`. -/
noncomputable def unipotentSubgroupMap :
    unipotentSubgroup ι J₀ →* unipotentSubgroup ι (J₀.map f) :=
  ((Units.map (stabilizerMap f)).comp (unipotentSubgroup ι J₀).subtype).codRestrict _ fun u => by
    have hu := u.property
    simp_all [unipotentSubgroup_def]

/-- `TauCeti.IsotropicParabolic.unipotentSubgroupMap f` is base change of the underlying units of
the stabilizer. -/
@[simp]
theorem coe_unipotentSubgroupMap_apply (u : unipotentSubgroup ι J₀) :
    (unipotentSubgroupMap f u : (stabilizer ι (J₀.map f))ˣ) =
      Units.map (stabilizerMap f) (u : (stabilizer ι J₀)ˣ) :=
  (rfl)

/-- Base change of the unipotent element with coordinates `(Y, Z)` has coordinates
`(Y.map f, Z.map f)`. -/
theorem unipotentSubgroupMap_unipotentSubgroupMk (hJ₀ : J₀ᵀ = -J₀) {Y : Matrix κ ι R}
    {Z : Matrix ι ι R} (hYZ : Z - Zᵀ = Yᵀ * J₀ * Y) :
    unipotentSubgroupMap f (unipotentSubgroupMk hJ₀ hYZ) =
      unipotentSubgroupMk (J₀ := J₀.map f) (Y := Y.map f) (Z := Z.map f)
        (transpose_map_of_transpose_eq_neg f hJ₀) (map_sub_transpose_map f hYZ) :=
  Subtype.ext <| Units.ext <| Subtype.ext <| by simp [unipotent_map]

/-- **Base change is equivariant for the Levi action**: it carries the conjugation action of
`(A, D)` on the unipotent kernel to the conjugation action of the base change of `(A, D)`. -/
@[simp]
theorem unipotentSubgroupMap_leviConjugation (x : GL ι R × (isometryMatrices J₀)ˣ)
    (u : unipotentSubgroup ι J₀) :
    unipotentSubgroupMap f (leviConjugation ι J₀ x u) =
      leviConjugation ι (J₀.map f) (leviFactorMap f x) (unipotentSubgroupMap f u) :=
  Subtype.ext <| by
    simp only [coe_unipotentSubgroupMap_apply, coe_leviConjugation_apply, map_mul, map_inv,
      leviSection_leviFactorMap]

/-! ### The Levi decomposition -/

/-- Base change of the semidirect product `U_P ⋊ (GL_ι(R) × Sp(J₀))`, acting by
`TauCeti.IsotropicParabolic.unipotentSubgroupMap` and `TauCeti.IsotropicParabolic.leviFactorMap`
on the two factors. -/
noncomputable def leviSemidirectProductMap :
    unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ) →*
      unipotentSubgroup ι (J₀.map f) ⋊[leviConjugation ι (J₀.map f)]
        (GL ι S × (isometryMatrices (J₀.map f))ˣ) :=
  SemidirectProduct.map (unipotentSubgroupMap f) (leviFactorMap f) fun x =>
    MonoidHom.ext fun u => unipotentSubgroupMap_leviConjugation f x u

/-- `TauCeti.IsotropicParabolic.leviSemidirectProductMap f` acts on the unipotent factor by
`TauCeti.IsotropicParabolic.unipotentSubgroupMap f`. -/
@[simp]
theorem leviSemidirectProductMap_left
    (x : unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ)) :
    (leviSemidirectProductMap f x).left = unipotentSubgroupMap f x.left :=
  (rfl)

/-- `TauCeti.IsotropicParabolic.leviSemidirectProductMap f` acts on the Levi factor by
`TauCeti.IsotropicParabolic.leviFactorMap f`. -/
@[simp]
theorem leviSemidirectProductMap_right
    (x : unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ)) :
    (leviSemidirectProductMap f x).right = leviFactorMap f x.right :=
  (rfl)

/-- **The Levi decomposition commutes with base change.** Base change of the product of a
unipotent element and a Levi matrix is the product of their base changes. -/
theorem unitsMap_stabilizerMap_leviDecompositionMulEquiv
    (x : unipotentSubgroup ι J₀ ⋊[leviConjugation ι J₀] (GL ι R × (isometryMatrices J₀)ˣ)) :
    Units.map (stabilizerMap f) (leviDecompositionMulEquiv ι J₀ x) =
      leviDecompositionMulEquiv ι (J₀.map f) (leviSemidirectProductMap f x) := by
  simp [leviDecompositionMulEquiv_apply]

/-- The inverse of the Levi decomposition commutes with base change. -/
theorem leviDecompositionMulEquiv_symm_unitsMap_stabilizerMap (g : (stabilizer ι J₀)ˣ) :
    (leviDecompositionMulEquiv ι (J₀.map f)).symm (Units.map (stabilizerMap f) g) =
      leviSemidirectProductMap f ((leviDecompositionMulEquiv ι J₀).symm g) := by
  rw [MulEquiv.symm_apply_eq, ← unitsMap_stabilizerMap_leviDecompositionMulEquiv,
    MulEquiv.apply_symm_apply]

/-! ### Affine coordinates on the unipotent part -/

/-- **The affine coordinates of the unipotent part commute with base change**: the coordinates
`(Y, Z - Z₀)` of the base change `(Y.map f, Z.map f)` are the base changes of the coordinates of
`(Y, Z)`. -/
theorem unipotentEquiv_map [LinearOrder ι] (hJ₀ : J₀.toBilin'.IsAlt) {Y : Matrix κ ι R}
    {Z : Matrix ι ι R} (h : unipotent J₀ Y Z ∈ stabilizer ι J₀) :
    unipotentEquiv (isAlt_toBilin'_map f hJ₀)
        ⟨(Y.map f, Z.map f), by rw [← unipotent_map]; exact map_mem_stabilizer_map f h⟩ =
      ((unipotentEquiv hJ₀ ⟨(Y, Z), h⟩).1.map f,
        ⟨(unipotentEquiv hJ₀ ⟨(Y, Z), h⟩).2.val.map f,
          (unipotentEquiv hJ₀ ⟨(Y, Z), h⟩).2.property.map f⟩) := by
  ext : 2 <;> simp [Matrix.map_sub]

end TauCeti.IsotropicParabolic
