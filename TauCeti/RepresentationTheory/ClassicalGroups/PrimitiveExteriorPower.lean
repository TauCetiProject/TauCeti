/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Lefschetz
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The primitive parts of the exterior powers of the standard symplectic representation

Let `V` be the standard representation of the symplectic group `Sp₂ᵣ(k)`, with standard basis
`e₁, …, eᵣ, f₁, …, fᵣ` and standard form `ω(v, w) = vᵀ J w`, so that `ω(fᵢ, eⱼ) = δᵢⱼ`. This file
makes the two basic operators on its exterior powers equivariant: the contraction
`κ : ⋀ⁿ⁺² V → ⋀ⁿ V` by `ω`, and the Lefschetz map `L : ⋀ⁿ V → ⋀ⁿ⁺² V`, exterior multiplication by
the inverse form `Ω = ∑ i, fᵢ ∧ eᵢ`. They satisfy `κ ∘ L - L ∘ κ = r - n` on `⋀ⁿ V`.

The **primitive part** `Pₙ ⊆ ⋀ⁿ V` is the subrepresentation of the elements killed by the
contraction. For `n ≤ r` it contains the vector `e₁ ∧ ⋯ ∧ eₙ`, which is an eigenvector of the upper
triangular elements of the group, of weight `ε₁ + ⋯ + εₙ`. Over a field of characteristic zero and
for `n < r`, the contraction `⋀ⁿ⁺² V → ⋀ⁿ V` is surjective, `⋀ⁿ⁺² V` is the direct sum of
`L (⋀ⁿ V)` and `Pₙ₊₂`, and `dim Pₙ₊₂ = C(2r, n + 2) - C(2r, n)`.

In characteristic zero the representations `Pₙ` with `1 ≤ n ≤ r` are the fundamental
representations of the symplectic group. Their irreducibility is not proved here.

## Main definitions

* `TauCeti.symplecticExteriorContraction`: the contraction, as an intertwining map.
* `TauCeti.symplecticExteriorLefschetz`: the Lefschetz map, as an intertwining map.
* `TauCeti.primitiveExteriorPower`: the primitive part, as a subrepresentation.
* `TauCeti.primitiveHighestVector`: the vector `e₁ ∧ ⋯ ∧ eₙ`.

## Main results

* `TauCeti.symplecticExteriorContraction_symplecticExteriorLefschetz`: the commutator formula.
* `TauCeti.symplecticExteriorContraction_surjective`: surjectivity of the contraction.
* `TauCeti.isCompl_range_symplecticExteriorLefschetz_primitiveExteriorPower`: the decomposition.
* `TauCeti.finrank_primitiveExteriorPower_add_two`: the dimension of the primitive part.
* `TauCeti.stdSymplecticRep_exteriorPower_primitiveHighestVector`: the weight of `e₁ ∧ ⋯ ∧ eₙ`.

The underlying linear algebra, for an arbitrary form with a symplectic basis, is in
`TauCeti.LinearAlgebra.ExteriorPower.Lefschetz`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129 (1991), §17.2.
-/

public section

noncomputable section

open Module

universe u

namespace TauCeti

section CommRing

variable (k : Type u) (r : ℕ) [CommRing k]

/-- The **contraction** `κ : ⋀ⁿ⁺² V → ⋀ⁿ V` by the standard symplectic form, as an intertwining map
of exterior powers of the standard representation `V` of the symplectic group. -/
def symplecticExteriorContraction (n : ℕ) :
    ((stdSymplecticRep k r).exteriorPower (n + 2)).IntertwiningMap
      ((stdSymplecticRep k r).exteriorPower n) where
  toLinearMap := (isAlt_stdSymplecticBilinForm k r).exteriorPowerContraction n
  isIntertwining' g := by
    have hB := isAlt_stdSymplecticBilinForm k r
    rw [Representation.exteriorPower_apply, Representation.exteriorPower_apply]
    exact LinearMap.ext <| hB.exteriorPowerContraction_map hB _
      (Representation.isInvariantForm_iff_isIsometry.1
        (isInvariantForm_stdSymplecticBilinForm k r) g).apply n

@[simp]
theorem symplecticExteriorContraction_toLinearMap (n : ℕ) :
    (symplecticExteriorContraction k r n).toLinearMap =
      (isAlt_stdSymplecticBilinForm k r).exteriorPowerContraction n :=
  (rfl)

@[simp]
theorem symplecticExteriorContraction_apply (n : ℕ) (x : ⋀[k]^(n + 2) (Fin r ⊕ Fin r → k)) :
    symplecticExteriorContraction k r n x =
      (isAlt_stdSymplecticBilinForm k r).exteriorPowerContraction n x :=
  (rfl)

/-- The **Lefschetz map** `L : ⋀ⁿ V → ⋀ⁿ⁺² V`, exterior multiplication by the inverse form
`Ω = ∑ i, fᵢ ∧ eᵢ`, as an intertwining map of exterior powers of the standard representation `V` of
the symplectic group. -/
def symplecticExteriorLefschetz (n : ℕ) :
    ((stdSymplecticRep k r).exteriorPower n).IntertwiningMap
      ((stdSymplecticRep k r).exteriorPower (n + 2)) where
  toLinearMap := (Pi.basisFun k (Fin r ⊕ Fin r)).symplecticLefschetz n
  isIntertwining' g := by
    rw [Representation.exteriorPower_apply, Representation.exteriorPower_apply]
    exact LinearMap.ext <| (Pi.basisFun k (Fin r ⊕ Fin r)).symplecticLefschetz_map_of_isIsometry
      (toMatrix_basisFun_stdSymplecticBilinForm k r)
      (Representation.isInvariantForm_iff_isIsometry.1
        (isInvariantForm_stdSymplecticBilinForm k r) g) n

@[simp]
theorem symplecticExteriorLefschetz_toLinearMap (n : ℕ) :
    (symplecticExteriorLefschetz k r n).toLinearMap =
      (Pi.basisFun k (Fin r ⊕ Fin r)).symplecticLefschetz n :=
  (rfl)

@[simp]
theorem symplecticExteriorLefschetz_apply (n : ℕ) (x : ⋀[k]^n (Fin r ⊕ Fin r → k)) :
    symplecticExteriorLefschetz k r n x =
      (Pi.basisFun k (Fin r ⊕ Fin r)).symplecticLefschetz n x :=
  (rfl)

/-- The **primitive part** `Pₙ` of the `n`-th exterior power of the standard representation of the
symplectic group: the subrepresentation of the elements killed by the contraction with the standard
symplectic form. It is everything for `n < 2`. -/
def primitiveExteriorPower (n : ℕ) :
    Subrepresentation ((stdSymplecticRep k r).exteriorPower n) where
  toSubmodule := (isAlt_stdSymplecticBilinForm k r).primitiveExteriorPower n
  apply_mem_toSubmodule g x hx := by
    have hB := isAlt_stdSymplecticBilinForm k r
    rw [LinearMap.BilinForm.IsAlt.mem_primitiveExteriorPower] at hx ⊢
    rw [Representation.exteriorPower_apply, exteriorPower.coe_map,
      hB.exteriorContraction_map hB _ (Representation.isInvariantForm_iff_isIsometry.1
        (isInvariantForm_stdSymplecticBilinForm k r) g).apply, hx, map_zero]

@[simp]
theorem primitiveExteriorPower_toSubmodule (n : ℕ) :
    (primitiveExteriorPower k r n).toSubmodule =
      (isAlt_stdSymplecticBilinForm k r).primitiveExteriorPower n :=
  (rfl)

/-- In degree `n + 2` the primitive part is the kernel of the contraction. -/
theorem primitiveExteriorPower_add_two (n : ℕ) :
    primitiveExteriorPower k r (n + 2) = (symplecticExteriorContraction k r n).ker :=
  Subrepresentation.toSubmodule_injective <|
    (isAlt_stdSymplecticBilinForm k r).primitiveExteriorPower_add_two n

/-- In the degrees `0` and `1` the primitive part is everything. -/
theorem primitiveExteriorPower_eq_top {n : ℕ} (hn : n < 2) : primitiveExteriorPower k r n = ⊤ :=
  Subrepresentation.toSubmodule_injective <|
    (isAlt_stdSymplecticBilinForm k r).primitiveExteriorPower_eq_top hn

/-- **The commutator formula** `κ ∘ L - L ∘ κ = r - (n + 2)` in degree `n + 2`. The coefficient is
an integer, not a truncated difference of natural numbers. -/
theorem symplecticExteriorContraction_symplecticExteriorLefschetz (n : ℕ)
    (x : ⋀[k]^(n + 2) (Fin r ⊕ Fin r → k)) :
    symplecticExteriorContraction k r (n + 2) (symplecticExteriorLefschetz k r (n + 2) x) =
      symplecticExteriorLefschetz k r n (symplecticExteriorContraction k r n x) +
        ((r : ℤ) - (n + 2 : ℕ)) • x := by
  simpa using (isAlt_stdSymplecticBilinForm k r).exteriorPowerContraction_symplecticLefschetz
    (toMatrix_basisFun_stdSymplecticBilinForm k r) n x

/-- On the primitive part of degree `n`, in particular on everything for `n < 2`, the contraction
undoes the Lefschetz map up to the factor `r - n`. -/
theorem symplecticExteriorContraction_symplecticExteriorLefschetz_of_mem {n : ℕ}
    {x : ⋀[k]^n (Fin r ⊕ Fin r → k)} (hx : x ∈ primitiveExteriorPower k r n) :
    symplecticExteriorContraction k r n (symplecticExteriorLefschetz k r n x) =
      ((r : ℤ) - n) • x := by
  have hB := isAlt_stdSymplecticBilinForm k r
  simpa using hB.exteriorPowerContraction_symplecticLefschetz_of_mem_primitive
    (toMatrix_basisFun_stdSymplecticBilinForm k r) hx

/-! ### The highest vector -/

/-- The vector `e₁ ∧ ⋯ ∧ eₙ` of the `n`-th exterior power of the standard representation of the
symplectic group, for `n ≤ r`. -/
def primitiveHighestVector {n : ℕ} (hn : n ≤ r) : ⋀[k]^n (Fin r ⊕ Fin r → k) :=
  exteriorPower.ιMulti k n fun i ↦ Pi.single (.inl (i.castLE hn)) 1

variable {r}

theorem primitiveHighestVector_eq_ιMulti {n : ℕ} (hn : n ≤ r) :
    primitiveHighestVector k r hn =
      exteriorPower.ιMulti k n fun i ↦ Pi.single (.inl (i.castLE hn)) 1 :=
  (rfl)

/-- The vector `e₁ ∧ ⋯ ∧ eₙ` is primitive. -/
theorem primitiveHighestVector_mem {n : ℕ} (hn : n ≤ r) :
    primitiveHighestVector k r hn ∈ primitiveExteriorPower k r n :=
  (isAlt_stdSymplecticBilinForm k r).ιMulti_mem_primitiveExteriorPower fun i j _ ↦ by
    rw [stdSymplecticBilinForm_single_single, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.zero_apply]

/-- **The vector `e₁ ∧ ⋯ ∧ eₙ` is an eigenvector of the upper triangular elements** of the
symplectic group. If `g` has block form `[[A, B], [0, D]]` with `A` upper triangular, then `g`
multiplies `e₁ ∧ ⋯ ∧ eₙ` by the product of the first `n` diagonal entries of `A`. On the diagonal
torus this is the weight `ε₁ + ⋯ + εₙ`. -/
theorem stdSymplecticRep_exteriorPower_primitiveHighestVector {n : ℕ} (hn : n ≤ r)
    {g : Matrix.symplecticGroup (Fin r) k} (hA : g.val.toBlocks₁₁.IsUpperTriangular)
    (hC : g.val.toBlocks₂₁ = 0) :
    (stdSymplecticRep k r).exteriorPower n g (primitiveHighestVector k r hn) =
      (∏ i : Fin n, g.val.toBlocks₁₁ (i.castLE hn) (i.castLE hn)) •
        primitiveHighestVector k r hn := by
  have hinl (i j : Fin r) (hij : j < i) : g.val (.inl i) (.inl j) = 0 := hA hij
  have hinr (i j : Fin r) : g.val (.inr i) (.inl j) = 0 := congrFun₂ hC i j
  -- `E` includes the span of `e₁, …, eₙ`, on which `g` acts by the triangular matrix `T`.
  let E : (Fin n → k) →ₗ[k] (Fin r ⊕ Fin r → k) :=
    (Pi.basisFun k (Fin n)).constr k fun i ↦ Pi.single (.inl (i.castLE hn)) 1
  let T : Matrix (Fin n) (Fin n) k :=
    .of fun i j ↦ g.val (.inl (i.castLE hn)) (.inl (j.castLE hn))
  have hE (i : Fin n) : E (Pi.basisFun k (Fin n) i) = Pi.single (.inl (i.castLE hn)) 1 :=
    (Pi.basisFun k (Fin n)).constr_basis k _ i
  have hT : T.IsUpperTriangular := fun i j hij ↦ hinl _ _ (by simpa using hij)
  have hcomm : (stdSymplecticRep k r g).comp E = E.comp T.mulVecLin := by
    refine (Pi.basisFun k (Fin n)).ext fun j ↦ ?_
    have hTj : T.mulVecLin (Pi.basisFun k (Fin n) j) = ∑ i, T i j • Pi.basisFun k (Fin n) i := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hTj, hE, stdSymplecticRep_apply_apply,
      Matrix.mulVec_single_one, map_sum]
    simp only [map_smul, hE]
    ext (i | i)
    · by_cases hi : (i : ℕ) < n
      · rw [Finset.sum_apply, Finset.sum_eq_single ⟨i, hi⟩] <;>
          simp +contextual [T, Fin.ext_iff, eq_comm]
      · have hij : j.castLE hn < i := Fin.lt_def.2 (by simp; omega)
        rw [Matrix.col_apply, hinl _ _ hij, Finset.sum_apply, Finset.sum_eq_zero]
        intro a _
        have : i ≠ a.castLE hn := fun h ↦ hi (h ▸ a.isLt)
        simp [this]
    · simp [hinr]
  have h := (Pi.basisFun k (Fin n)).map_ιMulti_eq_det_smul_of_comp_eq _ E E _ hcomm
  rw [Matrix.det_mulVecLin, Matrix.det_of_isUpperTriangular hT] at h
  simpa only [primitiveHighestVector, Representation.exteriorPower_apply, Function.comp_def, hE, T,
    Matrix.of_apply, Matrix.toBlocks₁₁] using h

end CommRing

section Field

variable (K : Type u) {r : ℕ} [Field K]

/-- The vector `e₁ ∧ ⋯ ∧ eₙ` is nonzero. -/
theorem primitiveHighestVector_ne_zero {n : ℕ} (hn : n ≤ r) :
    primitiveHighestVector K r hn ≠ 0 := by
  rw [primitiveHighestVector_eq_ιMulti, exteriorPower.ιMulti_ne_zero_iff]
  simpa [Function.comp_def] using (Pi.basisFun K (Fin r ⊕ Fin r)).linearIndependent.comp
    (fun i : Fin n ↦ .inl (i.castLE hn)) (Sum.inl_injective.comp (Fin.castLE_injective hn))

variable [CharZero K]

/-- **The contraction `κ : ⋀ⁿ⁺² V → ⋀ⁿ V` is surjective for `n < r`**, in characteristic zero. -/
theorem symplecticExteriorContraction_surjective {n : ℕ} (hn : n < r) :
    Function.Surjective (symplecticExteriorContraction K r n) :=
  (isAlt_stdSymplecticBilinForm K r).exteriorPowerContraction_surjective
    (toMatrix_basisFun_stdSymplecticBilinForm K r) (by simpa using hn)

/-- **The Lefschetz map `L : ⋀ⁿ V → ⋀ⁿ⁺² V` is injective for `n < r`**, in characteristic zero. -/
theorem symplecticExteriorLefschetz_injective {n : ℕ} (hn : n < r) :
    Function.Injective (symplecticExteriorLefschetz K r n) :=
  (Pi.basisFun K (Fin r ⊕ Fin r)).symplecticLefschetz_injective
    (toMatrix_basisFun_stdSymplecticBilinForm K r) (by simpa using hn)

/-- **The exterior power `⋀ⁿ⁺² V` is the direct sum of the image of `⋀ⁿ V` under the Lefschetz map
and the primitive part**, as representations of the symplectic group, for `n < r` and in
characteristic zero. -/
theorem isCompl_range_symplecticExteriorLefschetz_primitiveExteriorPower {n : ℕ} (hn : n < r) :
    IsCompl (symplecticExteriorLefschetz K r n).range (primitiveExteriorPower K r (n + 2)) :=
  Subrepresentation.isCompl_toSubmodule.1 <|
    (isAlt_stdSymplecticBilinForm K r).isCompl_range_symplecticLefschetz_primitiveExteriorPower
      (toMatrix_basisFun_stdSymplecticBilinForm K r) (by simpa using hn)

/-- **The dimension of the primitive part**: `dim Pₙ₊₂ + C(2r, n) = C(2r, n + 2)` for `n < r`, in
characteristic zero. -/
theorem finrank_primitiveExteriorPower_add_two {n : ℕ} (hn : n < r) :
    finrank K (primitiveExteriorPower K r (n + 2)).toSubmodule + (2 * r).choose n =
      (2 * r).choose (n + 2) := by
  rw [primitiveExteriorPower_toSubmodule]
  simpa using (isAlt_stdSymplecticBilinForm K r).finrank_primitiveExteriorPower_add_two
    (toMatrix_basisFun_stdSymplecticBilinForm K r) (n := n) (by simpa using hn)

end Field

end TauCeti
