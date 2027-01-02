/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Reindex
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Kottwitz

/-!
# The Iwahori subgroup of `GL_ι(F)` over a discretely valued field

Let `F` be a field with a valuative relation whose valuation ring `𝒪[F]` is a discrete valuation
ring, for instance a nonarchimedean local field. Let `ι` be a finite linear order, and `I` the
Iwahori subgroup of `GL_ι(F)`, of the matrices over `𝒪[F]` that are upper triangular modulo the
maximal ideal. The results for a field with a surjective valuation in `ℤᵐ⁰` apply to the
normalization of the valuation of `F`. This file states two of them in terms of `𝒪[F]` and the
normalized valuation of `F`: the affine Tits system in the group of the matrices whose determinant
has order zero, and for nonempty `ι` the existence of elements of the normalizer of `I` with
determinants of every order. No topology, completeness or finiteness of the residue field is
assumed.

## Main definitions

* `TauCeti.glAffineTitsSystem`: the affine Tits system of `GL_ι(F)`. The subgroup `B` is the Iwahori
  subgroup (`TauCeti.glAffineTitsSystem_subgroupB`), and `N` consists of the monomial matrices
  (`TauCeti.mem_glAffineTitsSystem_subgroupN_iff`). For empty `ι` it is the trivial Tits system
  (`TauCeti.glAffineTitsSystem_of_isEmpty`).

## Main results

* `TauCeti.map_iwahori_le_ker_kottwitzHom`: the Iwahori subgroup lies in the group of this Tits
  system.
* `TauCeti.exists_mem_normalizer_map_iwahori_normalizedValuation_det_eq`: if `ι` is nonempty,
  the normalizer of the Iwahori subgroup contains matrices with determinants of every order.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
-/

public section

open Matrix ValuativeRel

open scoped WithZero

namespace TauCeti

variable (F ι : Type*) [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]] [Fintype ι]
  [LinearOrder ι]

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

/-- The Iwahori subgroup lies in the group of the matrices whose determinant has order zero. -/
theorem map_iwahori_le_ker_kottwitzHom :
    𝓘[F, ι] ≤ (GeneralLinearGroup.kottwitzHom (valuation F).discreteNormalization).ker := by
  rw [(valuation F).map_iwahori_integer_eq_discreteNormalization]
  exact (valuation F).discreteNormalization.map_iwahori_le_ker_kottwitzHom ι

/-- **The affine Tits system of `GL_ι(F)`**, in the group of the matrices whose determinant has
order zero. The subgroup `B` is the Iwahori subgroup and `N` consists of the monomial matrices. -/
noncomputable def glAffineTitsSystem :
    TitsSystem (GeneralLinearGroup.kottwitzHom (ι := ι) (valuation F).discreteNormalization).ker :=
  (valuation F).discreteNormalization.glAffineTitsSystemOfLinearOrder ι
    (valuation F).discreteNormalization_surjective

/-- The affine Tits system of `GL_ι(F)` is the one of `GL_ι` over a field with a surjective
valuation in `ℤᵐ⁰`, for the normalization of the valuation of `F`. -/
theorem glAffineTitsSystem_def :
    glAffineTitsSystem F ι = (valuation F).discreteNormalization.glAffineTitsSystemOfLinearOrder ι
      (valuation F).discreteNormalization_surjective :=
  (rfl)

/-- For empty `ι` the affine Tits system is the trivial Tits system. -/
@[simp]
theorem glAffineTitsSystem_of_isEmpty [IsEmpty ι] : glAffineTitsSystem F ι = .trivial _ := by
  rw [glAffineTitsSystem_def, Valuation.glAffineTitsSystemOfLinearOrder_of_isEmpty]

/-- The subgroup `B` of the affine Tits system is the Iwahori subgroup, of the matrices over `𝒪[F]`
that are upper triangular modulo the maximal ideal. -/
@[simp]
theorem glAffineTitsSystem_subgroupB :
    (glAffineTitsSystem F ι).subgroupB = 𝓘[F, ι].subgroupOf _ := by
  rw [glAffineTitsSystem_def, Valuation.glAffineTitsSystemOfLinearOrder_subgroupB,
    (valuation F).map_iwahori_integer_eq_discreteNormalization]

variable {F ι} in
/-- The subgroup `N` of the affine Tits system consists of the monomial matrices: for some
permutation `σ` the entry at `(i, j)` vanishes unless `i = σ j`. -/
@[simp]
theorem mem_glAffineTitsSystem_subgroupN_iff
    {g : (GeneralLinearGroup.kottwitzHom (ι := ι) (valuation F).discreteNormalization).ker} :
    g ∈ (glAffineTitsSystem F ι).subgroupN ↔
      ∃ σ : Equiv.Perm ι, ∀ i j, i ≠ σ j → (g : GL ι F) i j = 0 := by
  rw [glAffineTitsSystem_def, Valuation.mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff]

/-- **The normalizer of the Iwahori subgroup meets every Kottwitz class**: if `ι` is nonempty, then
for every integer `k` some matrix in the normalizer of the Iwahori subgroup of `GL_ι(F)` has a
determinant of order `k`. -/
theorem exists_mem_normalizer_map_iwahori_normalizedValuation_det_eq [Nonempty ι]
    (k : Multiplicative ℤ) :
    ∃ w ∈ Subgroup.normalizer (𝓘[F, ι] : Set (GL ι F)),
      (valuation F).normalizedValuation (GeneralLinearGroup.det w) = k := by
  obtain ⟨w, hw, hk⟩ :=
    (valuation F).discreteNormalization.exists_mem_normalizer_map_iwahori_ord_det_eq ι
      (valuation F).discreteNormalization_surjective k.toAdd
  rw [← (valuation F).map_iwahori_integer_eq_discreteNormalization] at hw
  refine ⟨w, hw, Multiplicative.toAdd.injective ?_⟩
  rw [Valuation.toAdd_normalizedValuation_apply, GeneralLinearGroup.val_det_apply, hk]

end TauCeti
