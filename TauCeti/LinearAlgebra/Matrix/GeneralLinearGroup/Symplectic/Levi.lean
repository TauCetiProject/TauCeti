/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Short
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long

/-!
# The standard general-linear subgroup of the symplectic group

For a commutative ring `R`, an invertible matrix `A` acts on a free module and contragrediently
on its dual.  On the direct sum this gives the symplectic matrix

```text
             [ A       0    ]
levi(A)  =   [              ].
             [ 0   (A⁻¹)ᵀ ]
```

This file packages that construction as the injective homomorphism
`TauCeti.GLSymplectic.leviHom : GL l R →* GLSymplectic l R`, transports it to the
`Fin (m + m)` coordinates used by the symplectic group scheme, and identifies the images of
elementary transvections with the difference-root subgroups. It follows that over a field the
image of `SL_m` under the Levi embedding belongs to every subgroup containing all difference-root
elements, and that the full Levi image belongs once the diagonal Levi subgroup is also included.

The full-Levi result supplies the diagonal-block factor in symplectic Gaussian decomposition,
alongside the upper- and lower-unipotent factors.

## Main definitions

* `TauCeti.GLSymplectic.leviHom`: the general-linear Levi embedding in sum coordinates.
* `TauCeti.GLSymplecticFin.leviHom`: the same embedding in `Fin (m + m)` coordinates.

## Main results

* `TauCeti.GLSymplectic.exists_leviHom_eq_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero`: a
  symplectic matrix with vanishing off-diagonal blocks lies in the image of the Levi embedding.
* `TauCeti.GLSymplectic.exists_mulVec_single_eq_single`: the symplectic group is transitive on the
  standard basis vectors; `TauCeti.GLSymplectic.exists_mulVec_single_eq_single_and_swap`: it
  permutes the pairs of them, up to units.
* `TauCeti.GLSymplectic.leviHom_swap_mulVec_single_inl`,
  `TauCeti.GLSymplectic.leviHom_swap_mulVec_single_inr`: the Levi embedding of a transposition
  permutes the `e_a` and the `f_a`.
* `TauCeti.GLSymplectic.leviHom_injective` and
  `TauCeti.GLSymplecticFin.leviHom_injective`: both presentations are embeddings.
* `TauCeti.GLSymplecticFin.leviHom_transvection`: an elementary transvection maps to the
  corresponding difference-root element.
* `TauCeti.GLSymplecticFin.leviHom_toGL_mem_of_difference`: over a field, every element of the
  determinant-one Levi subgroup lies in any subgroup containing the difference-root elements.
* `TauCeti.GLSymplecticFin.leviHom_mem_of_difference_of_diagonal`: adding the diagonal Levi
  subgroup gives every general-linear Levi element.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§4.4 and 5.2.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §8.1.
-/

public section

open Matrix

namespace TauCeti

universe u

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]
variable {R : Type u} [CommRing R]

/-- The block-diagonal matrix `diag(A, (A⁻¹)ᵀ)` is symplectic. -/
private theorem leviMatrix_mem (A : GL l R) :
    Matrix.fromBlocks (A : Matrix l l R) 0 0
        ((A⁻¹ : GL l R) : Matrix l l R)ᵀ ∈ Matrix.symplecticGroup l R := by
  apply SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr
  rw [← Matrix.transpose_mul, ← Units.val_mul]
  simp

/-- The element of the symplectic group underlying the Levi homomorphism. -/
private noncomputable def leviElement (A : GL l R) : GLSymplectic l R :=
  ⟨ofSymplecticGroup l R
    ⟨Matrix.fromBlocks (A : Matrix l l R) 0 0
      ((A⁻¹ : GL l R) : Matrix l l R)ᵀ, leviMatrix_mem A⟩,
    ofSymplecticGroup_mem l R _⟩

@[simp]
private theorem coe_leviElement (A : GL l R) :
    (((leviElement A : GLSymplectic l R) : GL (l ⊕ l) R) :
        Matrix (l ⊕ l) (l ⊕ l) R) =
      Matrix.fromBlocks (A : Matrix l l R) 0 0
        ((A⁻¹ : GL l R) : Matrix l l R)ᵀ := by
  exact coe_ofSymplecticGroup l R _

/-- The general-linear group embedded as the standard Levi subgroup of the symplectic group:
`A ↦ diag(A, (A⁻¹)ᵀ)`. -/
noncomputable def leviHom : GL l R →* GLSymplectic l R where
  toFun := leviElement
  map_one' := by
    apply (mulEquivSymplecticGroup l R).injective
    apply Subtype.ext
    simpa only [coe_mulEquivSymplecticGroup, coe_leviElement, map_one,
      Submonoid.coe_one, Units.val_one, inv_one, Matrix.transpose_one] using
      (Matrix.fromBlocks_one (l := l) (m := l) (α := R))
  map_mul' A B := by
    apply (mulEquivSymplecticGroup l R).injective
    apply Subtype.ext
    simp only [coe_mulEquivSymplecticGroup, coe_leviElement, map_mul, Submonoid.coe_mul]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.val_mul]
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- The matrix underlying the Levi embedding is `diag(A, (A⁻¹)ᵀ)`. -/
@[simp]
theorem coe_leviHom (A : GL l R) :
    (((leviHom A : GLSymplectic l R) : GL (l ⊕ l) R) :
        Matrix (l ⊕ l) (l ⊕ l) R) =
      Matrix.fromBlocks (A : Matrix l l R) 0 0
        ((A⁻¹ : GL l R) : Matrix l l R)ᵀ := by
  rw [leviHom]
  exact coe_leviElement A

/-- **The image of the Levi embedding.** A symplectic matrix with vanishing off-diagonal blocks is
`diag(A, (A⁻¹)ᵀ)` for its upper left block `A`. -/
theorem exists_leviHom_eq_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero {M : GLSymplectic l R}
    (h₁₂ : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂ = 0)
    (h₂₁ : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0) :
    ∃ A : GL l R, (A : Matrix l l R) = ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ ∧
      M = leviHom A := by
  have hmem := SymplecticGroup.mem_iff_toBlocks.1 (mem_iff_mem_symplecticGroup.1 M.property)
  simp only [h₁₂, Matrix.mul_zero, sub_zero] at hmem
  have hDA := congrArg transpose hmem.2.2
  rw [transpose_mul, transpose_transpose, transpose_one] at hDA
  refine ⟨⟨_, _, mul_eq_one_comm.1 hDA, hDA⟩, rfl, Subtype.ext (Units.ext ?_)⟩
  rw [coe_leviHom]
  refine (eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero h₁₂ h₂₁).trans ?_
  simp

/-- The general-linear Levi homomorphism is injective. -/
theorem leviHom_injective : Function.Injective (leviHom : GL l R → GLSymplectic l R) := by
  intro A B hAB
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have h := congrArg
    (fun M : GLSymplectic l R =>
      (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl j))) hAB
  simpa only [coe_leviHom, Matrix.fromBlocks_apply₁₁] using h

/-- The Levi embedding commutes with extension of the value ring. -/
@[simp]
theorem map_leviHom {S : Type*} [CommRing S] (f : R →+* S) (A : GL l R) :
    GLSymplectic.map l f (leviHom A) =
      leviHom (Matrix.GeneralLinearGroup.map f A) := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply, coe_leviHom, coe_leviHom]
  have hinv_apply (a b : l) :
      f (((A⁻¹ : GL l R) : Matrix l l R)ᵀ a b) =
        (((Matrix.GeneralLinearGroup.map f A)⁻¹ : GL l S) : Matrix l l S)ᵀ a b := by
    simp [Matrix.GeneralLinearGroup.map]
  cases i with
  | inl i =>
      cases j with
      | inl j => simp only [Matrix.fromBlocks_apply₁₁, Matrix.GeneralLinearGroup.map_apply]
      | inr j => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
  | inr i =>
      cases j with
      | inl j => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
      | inr j =>
          simpa only [Matrix.fromBlocks_apply₂₂] using hinv_apply i j

/-- The Levi embedding of the permutation matrix exchanging `a` and `b` sends `e_a` to `e_b`. -/
theorem leviHom_swap_mulVec_single_inl (a b : l) :
    ((leviHom (GeneralLinearGroup.swap R a b) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ
      Pi.single (Sum.inl a) 1 = Pi.single (Sum.inl b) 1 := by
  rw [mulVec_single_one]
  ext (k | k)
  · simp [GeneralLinearGroup.swap, Matrix.swap, Pi.single_apply, Equiv.swap_apply_eq_iff]
  · simp

/-- The Levi embedding of the permutation matrix exchanging `a` and `b` sends `f_a` to `f_b`. -/
theorem leviHom_swap_mulVec_single_inr (a b : l) :
    ((leviHom (GeneralLinearGroup.swap R a b) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ
      Pi.single (Sum.inr a) 1 = Pi.single (Sum.inr b) 1 := by
  rw [mulVec_single_one]
  ext (k | k)
  · simp
  · simp [GeneralLinearGroup.swap, Matrix.swap, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- **The symplectic group permutes the pairs of standard basis vectors**, up to units: for all
indices `i` and `j`, over every commutative ring, some symplectic matrix maps the `i`-th basis
vector to the `j`-th one and the basis vector paired with the `i`-th one to a multiple by a unit of
the one paired with the `j`-th one. -/
theorem exists_mulVec_single_eq_single_and_swap (i j : l ⊕ l) :
    ∃ w : GLSymplectic l R,
      ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single i 1 = Pi.single j 1 ∧
      ∃ u : Rˣ, ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single i.swap 1 =
        Pi.single j.swap (u : R) := by
  -- Every pair is reached from each `(e_a, f_a)`.
  have h (a : l) (j : l ⊕ l) : ∃ w : GLSymplectic l R,
      ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl a) 1 = Pi.single j 1 ∧
      ∃ u : Rˣ, ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr a) 1 =
        Pi.single j.swap (u : R) := by
    rcases j with b | b
    · exact ⟨_, leviHom_swap_mulVec_single_inl a b, 1, leviHom_swap_mulVec_single_inr a b⟩
    · refine ⟨symJ l R * leviHom (GeneralLinearGroup.swap R a b), ?_, -1, ?_⟩
      · rw [GeneralLinearGroup.coe_subgroup_mul_mulVec, leviHom_swap_mulVec_single_inl, coe_symJ,
          J_mulVec_single_inl]
      · rw [GeneralLinearGroup.coe_subgroup_mul_mulVec, leviHom_swap_mulVec_single_inr, coe_symJ,
          J_mulVec_single_inr]
        simp [Pi.single_neg]
  obtain ⟨v, hv, c, hc⟩ := h (i.elim id id) i
  obtain ⟨w, hw, d, hd⟩ := h (i.elim id id) j
  refine ⟨w * v⁻¹, ?_, d * c⁻¹, ?_⟩
  · rw [← hv, ← hw, ← GeneralLinearGroup.coe_subgroup_mul_mulVec, inv_mul_cancel_right]
  · have hi : Pi.single i.swap (1 : R) = (↑c⁻¹ : R) • Pi.single i.swap (c : R) := by
      rw [← Pi.single_smul, smul_eq_mul, Units.inv_mul]
    rw [hi, mulVec_smul, ← hc, ← GeneralLinearGroup.coe_subgroup_mul_mulVec, inv_mul_cancel_right,
      hd, ← Pi.single_smul, smul_eq_mul, Units.val_mul, mul_comm]

/-- **The symplectic group is transitive on the standard basis vectors**, over every commutative
ring. -/
theorem exists_mulVec_single_eq_single (i j : l ⊕ l) :
    ∃ w : GLSymplectic l R,
      ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single i 1 = Pi.single j 1 :=
  (exists_mulVec_single_eq_single_and_swap i j).imp fun _ h ↦ h.1

end GLSymplectic

namespace GLSymplecticFin

variable {m : ℕ} {R : Type u} [CommRing R]

/-- The standard general-linear Levi embedding in the `Fin (m + m)` coordinates used by the
symplectic group scheme. -/
noncomputable def leviHom : GL (Fin m) R →* GLSymplecticFin m R :=
  (mulEquivGLSymplectic m R).symm.toMonoidHom.comp GLSymplectic.leviHom

/-- Transporting the `Fin`-indexed Levi embedding to sum coordinates recovers
`TauCeti.GLSymplectic.leviHom`. -/
@[simp]
theorem mulEquivGLSymplectic_leviHom (A : GL (Fin m) R) :
    mulEquivGLSymplectic m R (leviHom A) = GLSymplectic.leviHom A := by
  rw [leviHom]
  simp

/-- The matrix underlying the `Fin`-indexed Levi embedding is the block-diagonal Levi matrix,
transported from sum coordinates along `finSumFinEquiv`. -/
@[simp]
theorem coe_leviHom (A : GL (Fin m) R) :
    (((leviHom A : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) R) 0 0
        ((A⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)ᵀ).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  have h := congrArg
    (fun M : GLSymplectic (Fin m) R =>
      (((M : GL (Fin m ⊕ Fin m) R) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)))
    (mulEquivGLSymplectic_leviHom A)
  simpa only [coe_mulEquivGLSymplectic, Equiv.coe_reindexGL, Equiv.symm_symm,
    Matrix.submatrix_apply, Equiv.apply_symm_apply, GLSymplectic.coe_leviHom] using h

/-- The `Fin`-indexed Levi embedding commutes with extension of the value ring. -/
@[simp]
theorem map_leviHom {S : Type*} [CommRing S] (f : R →+* S) (A : GL (Fin m) R) :
    GLSymplecticFin.map m R f (leviHom A) =
      leviHom (Matrix.GeneralLinearGroup.map f A) := by
  apply (mulEquivGLSymplectic m S).injective
  rw [mulEquivGLSymplectic_map, mulEquivGLSymplectic_leviHom, GLSymplectic.map_leviHom,
    mulEquivGLSymplectic_leviHom]

/-- The `Fin`-indexed Levi homomorphism is injective. -/
theorem leviHom_injective : Function.Injective (leviHom : GL (Fin m) R → GLSymplecticFin m R) :=
  (mulEquivGLSymplectic m R).symm.injective.comp GLSymplectic.leviHom_injective

/-- An elementary transvection maps under the symplectic Levi embedding to the corresponding
difference-root element. -/
@[simp]
theorem leviHom_transvection {i j : Fin m} (hij : i ≠ j) (c : R) :
    leviHom (Matrix.SpecialLinearGroup.transvection hij c).toGL =
      differenceShortRootUnit hij c := by
  apply (mulEquivGLSymplectic m R).injective
  rw [mulEquivGLSymplectic_leviHom]
  apply Subtype.ext
  have hfirst := reindexGL_transvectionUnit (R := R)
    (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) c
  have hsecond := reindexGL_transvectionUnit (R := R)
    (Sum.inr j) (Sum.inr i) (Sum.inr_injective.ne hij.symm) (-c)
  rw [coe_mulEquivGLSymplectic, coe_differenceShortRootUnit, map_mul, hfirst, hsecond]
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [GLSymplectic.coe_leviHom]
  have hinv :
      Matrix.GeneralLinearGroup.inverseTranspose
          (transvectionUnit hij c) = transvectionUnit hij.symm (-c) :=
    inverseTranspose_transvectionUnit hij c
  have hcoeInv := congrArg
    (fun g : GL (Fin m) R => (g : Matrix (Fin m) (Fin m) R)) hinv
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose] at hcoeInv
  rw [toGL_transvection_eq_transvectionUnit hij c, hcoeInv]
  symm
  simpa only [coe_transvectionUnit] using
    congrFun (congrFun (coe_differenceShortRootTransvectionUnits hij c) a) b

/-- Over a field, every determinant-one element of the general-linear Levi subgroup belongs to
any subgroup containing all difference-root elements. -/
theorem leviHom_toGL_mem_of_difference {K : Type*} [Field K]
    (H : Subgroup (GLSymplecticFin m K))
    (hdifference : ∀ {i j : Fin m} (hij : i ≠ j) (c : K),
      differenceShortRootUnit hij c ∈ H)
    (A : Matrix.SpecialLinearGroup (Fin m) K) : leviHom A.toGL ∈ H := by
  let P : Subgroup (Matrix.SpecialLinearGroup (Fin m) K) :=
    H.comap (leviHom.comp Matrix.SpecialLinearGroup.toGL)
  have hclosure : Subgroup.closure
      (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
        Matrix.TransvectionStruct (Fin m) K → Matrix.SpecialLinearGroup (Fin m) K)) ≤ P := by
    apply (Subgroup.closure_le P).mpr
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, j, hij, c⟩ := t
    dsimp only [P]
    apply (Subgroup.mem_comap).mpr
    rw [MonoidHom.comp_apply, Matrix.TransvectionStruct.toSpecialLinearGroup_mk,
      leviHom_transvection]
    exact hdifference hij c
  have htop := Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
    (ι := Fin m) (K := K)
  have hA : A ∈ P := by
    apply hclosure
    rw [htop]
    exact Subgroup.mem_top A
  exact Subgroup.mem_comap.mp hA

/-- Every general-linear Levi element belongs to a subgroup containing all difference-root
elements and every diagonal Levi element. -/
theorem leviHom_mem_of_difference_of_diagonal {K : Type*} [Field K]
    (H : Subgroup (GLSymplecticFin m K))
    (hdifference : ∀ {i j : Fin m} (hij : i ≠ j) (c : K),
      differenceShortRootUnit hij c ∈ H)
    (hdiagonal : ∀ s : Fin m → Kˣ, leviHom (GeneralLinearGroup.diagonal s) ∈ H)
    (A : GL (Fin m) K) : leviHom A ∈ H := by
  let P : Matrix (Fin m) (Fin m) K → Prop := fun M ↦
    ∀ hM : M.det ≠ 0, leviHom (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM) ∈ H
  have hA : P (A : Matrix (Fin m) (Fin m) K) := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P _ A.det_ne_zero
    · intro D hD _
      have hentry (i : Fin m) : D i ≠ 0 := by
        intro hi
        apply hD
        rw [Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      let d : Fin m → Kˣ := fun i ↦ Units.mk0 (D i) (hentry i)
      convert hdiagonal d using 1
      apply congrArg leviHom
      apply Units.ext
      exact (GeneralLinearGroup.coe_diagonal_apply d).symm
    · rintro ⟨i, j, hij, c⟩ _
      simp only [Matrix.TransvectionStruct.toMatrix_mk]
      rw [Matrix.GeneralLinearGroup.mkOfDetNeZero_transvection hij c]
      rw [leviHom_transvection]
      exact hdifference hij c
    · intro M N hM hN ihM ihN _
      rw [Matrix.GeneralLinearGroup.mkOfDetNeZero_mul M N hM hN, map_mul]
      exact H.mul_mem (ihM hM) (ihN hN)
  have hA' := hA A.det_ne_zero
  convert hA' using 1
  apply congrArg leviHom
  exact (Matrix.GeneralLinearGroup.mkOfDetNeZero_coe A).symm

end GLSymplecticFin

end TauCeti
