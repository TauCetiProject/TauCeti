/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Reindex
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

/-!
# The Iwahori subgroup of `GL_ι(F)` over a nonarchimedean local field

Let `F` be a nonarchimedean local field, `ι` a finite linear order, and `I` the Iwahori subgroup of
`GL_ι(F)`, of the matrices over `𝒪[F]` that are upper triangular modulo the maximal ideal. The
results for a field with a surjective valuation in `ℤᵐ⁰` apply to the normalization of the valuation
of `F`. This file states two of them in terms of `𝒪[F]` and the normalized valuation of `F`: the
affine Tits system in the group of the matrices whose determinant has order zero, and the elements
of the normalizer of `I`, whose determinants have every order.

## Main definitions

* `TauCeti.glAffineTitsSystem`: the affine Tits system of `GL_ι(F)`. The subgroup `B` is the Iwahori
  subgroup (`TauCeti.glAffineTitsSystem_subgroupB`), and `N` consists of the monomial matrices
  (`TauCeti.mem_glAffineTitsSystem_subgroupN_iff`).

## Main results

* `TauCeti.map_iwahori_le_ker_kottwitzHom`: the Iwahori subgroup lies in the group of this Tits
  system.
* `TauCeti.exists_mem_normalizer_map_iwahori_normalizedValuation_det_eq`: the normalizer of the
  Iwahori subgroup contains matrices with determinants of every order.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
-/

public section

open Matrix ValuativeRel

open scoped WithZero

namespace TauCeti

variable (F ι : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι]

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

/-- The Iwahori subgroup over `𝒪[F]` is the one for the normalization of the valuation of `F`. -/
private theorem map_iwahori_eq :
    𝓘[F, ι] = (iwahori ι (valuation F).discreteNormalization.valuationSubring).map
      (GeneralLinearGroup.map
        (algebraMap (valuation F).discreteNormalization.valuationSubring F)) := by
  rw [Valuation.valuationSubring_discreteNormalization, (valuation F).map_iwahori_integer_eq]

/-- The Iwahori subgroup lies in the group of the matrices whose determinant has order zero. -/
theorem map_iwahori_le_ker_kottwitzHom :
    𝓘[F, ι] ≤ (GeneralLinearGroup.kottwitzHom (valuation F).discreteNormalization).ker := by
  rw [map_iwahori_eq]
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

/-- The subgroup `B` of the affine Tits system is the Iwahori subgroup, of the matrices over `𝒪[F]`
that are upper triangular modulo the maximal ideal. -/
@[simp]
theorem glAffineTitsSystem_subgroupB :
    (glAffineTitsSystem F ι).subgroupB = 𝓘[F, ι].subgroupOf _ := by
  rw [glAffineTitsSystem_def, Valuation.glAffineTitsSystemOfLinearOrder_subgroupB, map_iwahori_eq]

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
      normalizedValuation F (GeneralLinearGroup.det w) = k := by
  obtain ⟨w, hw, hk⟩ :=
    (valuation F).discreteNormalization.exists_mem_normalizer_map_iwahori_ord_det_eq ι
      (valuation F).discreteNormalization_surjective k.toAdd
  rw [← map_iwahori_eq] at hw
  refine ⟨w, hw, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_normalizedValuation_eq_ord, GeneralLinearGroup.val_det_apply, hk]

end TauCeti
