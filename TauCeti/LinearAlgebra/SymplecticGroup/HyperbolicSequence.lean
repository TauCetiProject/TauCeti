/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Unimodular
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Transitivity of the symplectic group on hyperbolic sequences

Let `R` be a principal ideal domain, such as `ℤ`, and give `R^{2g}`, with coordinates indexed by
`l ⊕ l`, its standard symplectic form `(v, w) ↦ v ⬝ᵥ J *ᵥ w`. A **hyperbolic sequence** of
length `k` is a family `x` indexed by `κ ⊕ κ`, with `κ` of size `k`, whose Gram matrix is the
standard matrix `Matrix.J κ R`: the vectors `x (inl a)` and `x (inr a)` form a hyperbolic pair for
each `a`, and pairs with different indices are orthogonal. The standard basis vectors at the
positions `Sum.map e e a`, for an embedding `e : κ ↪ l`, form the standard hyperbolic sequence.

This file shows that `Sp_{2g}(R)` acts transitively on the hyperbolic sequences of each length.
A family is the image of the standard hyperbolic sequence under a symplectic matrix exactly when
it is a hyperbolic sequence (`TauCeti.exists_mem_symplecticGroup_mulVec_single_eq_iff`), and any
two hyperbolic sequences of the same length differ by a symplectic matrix
(`TauCeti.exists_mem_symplecticGroup_mulVec_eq`). The input is the extension of a hyperbolic
family to a symplectic basis of a unimodular alternating form over a principal ideal domain,
`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_sumMap_inl_eq_of_isPerfPair`: the matrix
whose columns are such a basis is symplectic.

Together with the description of the pointwise stabilizer of the standard sequence placed on the
last summand of `l ⊕ κ` as the image of `h ↦ SymplecticGroup.sum (h, 1)`
(`SymplecticGroup.exists_sum_one_eq_iff_mulVec_single`), this identifies the hyperbolic sequences
of length `k` in `ℤ^{2g}` with the cosets `Sp_{2g}(ℤ) / Sp_{2(g - k)}(ℤ)`. This is the input from
which the homology of `Sp_{2g}(ℤ)` acting on the complex of hyperbolic unimodular sequences is
computed in the proof of homological stability for symplectic groups.

## Main results

* `SymplecticGroup.toBilin'_J_mulVec_mulVec`: a symplectic matrix preserves the standard
  symplectic form.
* `TauCeti.exists_mem_symplecticGroup_mulVec_single_eq_iff`: a family is the image of the
  standard hyperbolic sequence under a symplectic matrix exactly when it is a hyperbolic sequence.
* `TauCeti.exists_mem_symplecticGroup_mulVec_eq`: **`Sp_{2g}(R)` acts transitively on hyperbolic
  sequences of each length**, over a principal ideal domain `R`.

## References

* R. Charney, *A generalization of a theorem of Vogtmann*, J. Pure Appl. Algebra 44 (1987),
  107–125, Section 4.
* B. Mirzaii and W. van der Kallen, *Homology stability for unitary groups*, Doc. Math. 7 (2002),
  143–166, Section 3.
-/

public section

open Matrix

variable {R : Type*} [CommRing R] {l : Type*} [Fintype l] [DecidableEq l]

namespace SymplecticGroup

/-- **A symplectic matrix preserves the standard symplectic form**: if `A` is symplectic, then
`(A *ᵥ v) ⬝ᵥ J *ᵥ (A *ᵥ w) = v ⬝ᵥ J *ᵥ w`. -/
theorem toBilin'_J_mulVec_mulVec {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ symplecticGroup l R)
    (v w : l ⊕ l → R) : toBilin' (J l R) (A *ᵥ v) (A *ᵥ w) = toBilin' (J l R) v w := by
  have h := congrArg (fun N => toBilin' N v w) (mem_iff'.1 hA)
  simpa only [← toBilin'_comp, LinearMap.BilinForm.comp_apply, mulVecLin_apply] using h

end SymplecticGroup

namespace TauCeti

variable {κ : Type*} [DecidableEq κ]

/-- **The orbit of the standard hyperbolic sequence.** Over a principal ideal domain, a family `x`
indexed by `κ ⊕ κ` in `R^{2g} = R^{l ⊕ l}` is the image of the standard basis vectors at the
positions `Sum.map e e a` under a symplectic matrix exactly when its Gram matrix for the standard
symplectic form is `Matrix.J κ R`, that is, when it is a hyperbolic sequence. -/
theorem exists_mem_symplecticGroup_mulVec_single_eq_iff [IsDomain R] [IsPrincipalIdealRing R]
    (x : κ ⊕ κ → l ⊕ l → R) (e : κ ↪ l) :
    (∃ A ∈ symplecticGroup l R, ∀ a, A *ᵥ Pi.single (Sum.map e e a) 1 = x a) ↔
      ∀ a b, toBilin' (J l R) (x a) (x b) = J κ R a b := by
  have := Finite.of_injective e e.injective
  have := Fintype.ofFinite κ
  constructor
  · rintro ⟨A, hA, hx⟩ a b
    rw [← hx, ← hx, SymplecticGroup.toBilin'_J_mulVec_mulVec hA, toBilin'_single]
    rcases a with a | a <;> rcases b with b | b <;> simp [J, Matrix.one_apply]
  intro hx
  have hJ : LinearMap.BilinForm.toMatrix (Pi.basisFun R (l ⊕ l)) (toBilin' (J l R)) = J l R := by
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
  have := LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J hJ
  obtain ⟨m, b, hb, hbx⟩ :=
    (isAlt_toBilin'_J l R).exists_basis_toMatrix_eq_J_sumMap_inl_eq_of_isPerfPair hx
  -- Reindex `b` along an identification `κ ⊕ Fin m ≃ l` extending `e`.
  have hcard : Fintype.card κ + m = Fintype.card l := by
    have h := Fintype.card_congr (b.indexEquiv (Pi.basisFun R (l ⊕ l)))
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ : κ ⊕ Fin m ≃ l, ∀ a, σ.symm (e a) = .inl a := by
    have hc : Fintype.card {y // y ∉ Set.range e} = m := by
      rw [Fintype.card_subtype_compl, Set.card_range_of_injective e.injective]
      omega
    refine ⟨(Equiv.sumCongr (Equiv.ofInjective e e.injective)
      (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.sumCompl (· ∈ Set.range e)),
      fun a => ?_⟩
    simp
  set b' := b.reindex (Equiv.sumCongr σ σ)
  have hb' : LinearMap.BilinForm.toMatrix b' (toBilin' (J l R)) = J l R := by
    rw [LinearMap.BilinForm.toMatrix_reindex, hb, reindex_sumCongr_J]
  -- The matrix whose columns are the vectors of `b'` is symplectic and has the columns `x a`.
  refine ⟨(Pi.basisFun R (l ⊕ l)).toMatrix b',
    LinearMap.BilinForm.basis_toMatrix_mem_symplecticGroup_of_toMatrix_eq_J hJ hb', fun a => ?_⟩
  ext y
  rw [mulVec_single_one, col_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
    Module.Basis.reindex_apply, ← hbx]
  rcases a with a | a <;> simp [hσ]

/-- **`Sp_{2g}(R)` acts transitively on hyperbolic sequences of each length.** Over a principal
ideal domain, any two families indexed by `κ ⊕ κ` in `R^{2g} = R^{l ⊕ l}` whose Gram matrices for
the standard symplectic form are `Matrix.J κ R` differ by a symplectic matrix. -/
theorem exists_mem_symplecticGroup_mulVec_eq [Finite κ] [IsDomain R] [IsPrincipalIdealRing R]
    {x y : κ ⊕ κ → l ⊕ l → R} (hx : ∀ a b, toBilin' (J l R) (x a) (x b) = J κ R a b)
    (hy : ∀ a b, toBilin' (J l R) (y a) (y b) = J κ R a b) :
    ∃ A ∈ symplecticGroup l R, ∀ a, A *ᵥ x a = y a := by
  have := Fintype.ofFinite κ
  -- A hyperbolic sequence is linearly independent, so `κ` embeds in `l`.
  obtain ⟨e⟩ : Nonempty (κ ↪ l) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h := (LinearMap.BilinForm.linearIndependent_of_apply_eq_J _ hx).fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum] at h
    omega
  obtain ⟨A, hA, hAx⟩ := (exists_mem_symplecticGroup_mulVec_single_eq_iff x e).2 hx
  obtain ⟨C, hC, hCy⟩ := (exists_mem_symplecticGroup_mulVec_single_eq_iff y e).2 hy
  -- `C * A⁻¹` carries `x` to `y`.
  refine ⟨C * A⁻¹, mul_mem hC (by simpa [SymplecticGroup.coe_inv'] using
    (⟨A, hA⟩⁻¹ : symplecticGroup l R).property), fun a => ?_⟩
  rw [← hAx, ← hCy, mulVec_mulVec, mul_assoc,
    nonsing_inv_mul A (SymplecticGroup.symplectic_det hA), mul_one]

end TauCeti
