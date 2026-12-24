/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
import TauCeti.Algebra.Homology.Embedding.CochainComplex

/-!
# Shifted duality of cochain complexes supported in finitely many degrees

Let `K` and `L` be cochain complexes of modules over a commutative ring `R`, indexed by `ℕ` and zero
in the degrees above `N`. Suppose that `Lⁱ` is identified with the dual of `Kʲ` for `i + j = N`, and
that the differential of `L` is the transpose of the differential of `K` up to the sign
`(-1)^(N + j)`. Then the extension of `L` by zero to a complex indexed by `ℤ`, shifted by `N`, is
the dual complex `CochainComplex.linearDual` of the extension of `K`
(`CochainComplex.extendShiftIsoLinearDual`). This is the shape of a duality statement
`K∨ ≅ L[N]`, for instance for the complexes that compute the cohomology of a group with Poincaré
duality in dimension `N`. The identification is natural
(`CochainComplex.extendShiftIsoLinearDual_hom_naturality`).

The sign is the one of the differential `d f = (-1)^(|f| + 1) f ∘ d` of the dual complex, combined
with the sign `(-1)^N` of the differential of the shift by `N`.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

private theorem isZero_extend_embeddingUpNat_X {K : CochainComplex (ModuleCat.{u} R) ℕ} {N : ℕ}
    (hK : ∀ n, N < n → IsZero (K.X n)) {m : ℤ} (hm : m < 0 ∨ N < m) :
    IsZero ((K.extend embeddingUpNat).X m) :=
  have := isStrictlyLE_extend_embeddingUpNat hK
  isZero_X_of_notMem_Icc (K.extend embeddingUpNat) 0 N (by rw [Finset.mem_Icc]; omega)

variable {K L : CochainComplex (ModuleCat.{u} R) ℕ} {N : ℕ}
  (hK : ∀ n, N < n → IsZero (K.X n)) (hL : ∀ n, N < n → IsZero (L.X n))
  (α : ∀ i j, i + j = N → (L.X i ≃ₗ[R] Module.Dual R (K.X j)))

/-- The components of `CochainComplex.extendShiftIsoLinearDual`. -/
private def extendShiftXIsoLinearDual (n : ℤ) :
    ((L.extend embeddingUpNat)⟦(N : ℤ)⟧).X n ≅ (linearDual R (K.extend embeddingUpNat)).X n :=
  if h : 0 ≤ n + N ∧ n ≤ 0 then
    L.extendXIso embeddingUpNat (i := (n + N).toNat) (by simp; omega) ≪≫
      ((α (n + N).toNat (-n).toNat (by omega)).trans
        ((K.extendXIso embeddingUpNat (i := (-n).toNat) (i' := -n)
          (by simp; omega)).toLinearEquiv.dualMap.trans
        (linearDualXEquiv (K.extend embeddingUpNat) (neg_add_cancel n)).symm)).toModuleIso
  else
    IsZero.iso (isZero_extend_embeddingUpNat_X hL (m := n + N) (by omega))
      (isZero_linearDual_X (neg_add_cancel n) (isZero_extend_embeddingUpNat_X hK (by omega)))

private theorem extendShiftXIsoLinearDual_hom_apply {n m : ℤ} (h : m + n = 0) {i j : ℕ}
    (hij : i + j = N) (hi : embeddingUpNat.f i = n + N) (hj : embeddingUpNat.f j = m)
    (x : ((L.extend embeddingUpNat)⟦(N : ℤ)⟧).X n) (y : (K.extend embeddingUpNat).X m) :
    linearDualXEquiv (K.extend embeddingUpNat) h
        ((extendShiftXIsoLinearDual hK hL α n).hom.hom x) y =
      α i j hij ((L.extendXIso embeddingUpNat hi).hom.hom x)
        ((K.extendXIso embeddingUpNat hj).hom.hom y) := by
  obtain rfl : m = -n := by omega
  obtain rfl : (n + N).toNat = i := by simp at hi; omega
  obtain rfl : (-n).toNat = j := by simp at hj; omega
  have h : 0 ≤ n + N ∧ n ≤ 0 := by simp at hi hj; omega
  rw [extendShiftXIsoLinearDual, dite_eq_left h]
  simp

variable (comm : ∀ i j (h : i + (j + 1) = N) (x : L.X i) (y : K.X j),
  α (i + 1) j ((Nat.add_right_comm i 1 j).trans h) ((L.d i (i + 1)).hom x) y =
    (N + j : ℤ).negOnePow • α i (j + 1) h x ((K.d j (j + 1)).hom y))

/-- **Shifted duality.** Let `K` and `L` be complexes of modules that are zero above degree `N`,
with identifications of `Lⁱ` with the dual of `Kʲ` for `i + j = N`, under which the differentials
are transposes of each other up to the sign `(-1)^(N + j)`. Then `L[N]` is the dual complex of
`K`. -/
def extendShiftIsoLinearDual :
    (L.extend embeddingUpNat)⟦(N : ℤ)⟧ ≅ linearDual R (K.extend embeddingUpNat) :=
  HomologicalComplex.Hom.isoOfComponents (extendShiftXIsoLinearDual hK hL α) (by
    rintro n _ rfl
    by_cases h : 0 ≤ n + N ∧ n + 1 ≤ 0
    · have hi : embeddingUpNat.f (n + N).toNat = n + N := by simp; omega
      have hi' : embeddingUpNat.f ((n + N).toNat + 1) = n + 1 + N := by simp; omega
      have hj : embeddingUpNat.f (-(n + 1)).toNat = -(n + 1) := by simp; omega
      have hj' : embeddingUpNat.f ((-(n + 1)).toNat + 1) = -n := by simp; omega
      have hsign : (N : ℤ).negOnePow * (N + (-(n + 1)).toNat : ℤ).negOnePow =
          (n + 1).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
        exact ⟨N - (n + 1), by omega⟩
      refine linearDual_X_hom_ext (neg_add_cancel (n + 1)) fun x y ↦ ?_
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [linearDualXEquiv_d_apply (neg_add_cancel n) (neg_add_cancel (n + 1)),
        extendShiftXIsoLinearDual_hom_apply hK hL α _ (by omega) hi hj',
        extendShiftXIsoLinearDual_hom_apply hK hL α _ (by omega) hi' hj,
        CochainComplex.shiftFunctor_obj_d', HomologicalComplex.extend_d_eq _ _ hi hi',
        HomologicalComplex.extend_d_eq _ _ hj hj']
      simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply,
        map_zsmul_unit, ModuleCat.hom_inv_apply]
      rw [comm _ _ (by omega), smul_smul, hsign]
    · by_cases h' : 0 ≤ n + N
      · exact (isZero_linearDual_X (neg_add_cancel _)
          (isZero_extend_embeddingUpNat_X hK (by omega))).eq_of_tgt _ _
      · exact (isZero_extend_embeddingUpNat_X hL (m := n + N) (by omega)).eq_of_src _ _)

/-- The isomorphism `L[N] ≅ K∨` is given in degree `n` by the identification of `Lⁱ` with the dual
of `Kʲ`, for `i = n + N` and `j = -n`. -/
theorem linearDualXEquiv_extendShiftIsoLinearDual_hom_f_apply {n m : ℤ} (h : m + n = 0) {i j : ℕ}
    (hij : i + j = N) (hi : embeddingUpNat.f i = n + N) (hj : embeddingUpNat.f j = m)
    (x : ((L.extend embeddingUpNat)⟦(N : ℤ)⟧).X n) (y : (K.extend embeddingUpNat).X m) :
    linearDualXEquiv (K.extend embeddingUpNat) h
        (((extendShiftIsoLinearDual hK hL α comm).hom.f n).hom x) y =
      α i j hij ((L.extendXIso embeddingUpNat hi).hom.hom x)
        ((K.extendXIso embeddingUpNat hj).hom.hom y) :=
  extendShiftXIsoLinearDual_hom_apply hK hL α h hij hi hj x y

/-- **Naturality of shifted duality.** If morphisms `φ : K ⟶ K'` and `ψ : L' ⟶ L` are transposes of
each other under the identifications of the terms, then the isomorphisms `L[N] ≅ K∨` and
`L'[N] ≅ K'∨` carry `ψ[N]` to the transpose of `φ`. -/
theorem extendShiftIsoLinearDual_hom_naturality {K' L' : CochainComplex (ModuleCat.{u} R) ℕ}
    (hK' : ∀ n, N < n → IsZero (K'.X n)) (hL' : ∀ n, N < n → IsZero (L'.X n))
    (α' : ∀ i j, i + j = N → (L'.X i ≃ₗ[R] Module.Dual R (K'.X j)))
    (comm' : ∀ i j (h : i + (j + 1) = N) (x : L'.X i) (y : K'.X j),
      α' (i + 1) j ((Nat.add_right_comm i 1 j).trans h) ((L'.d i (i + 1)).hom x) y =
        (N + j : ℤ).negOnePow • α' i (j + 1) h x ((K'.d j (j + 1)).hom y))
    (φ : K ⟶ K') (ψ : L' ⟶ L)
    (hφ : ∀ i j (h : i + j = N) (x : L'.X i) (y : K.X j),
      α i j h ((ψ.f i).hom x) y = α' i j h x ((φ.f j).hom y)) :
    (HomologicalComplex.extendMap ψ embeddingUpNat)⟦(N : ℤ)⟧' ≫
        (extendShiftIsoLinearDual hK hL α comm).hom =
      (extendShiftIsoLinearDual hK' hL' α' comm').hom ≫
        TauCeti.linearHomComplexPrecomp R (HomologicalComplex.extendMap φ embeddingUpNat) _ := by
  ext n : 1
  by_cases h : 0 ≤ n + N ∧ n ≤ 0
  · have hi : embeddingUpNat.f (n + N).toNat = n + N := by simp; omega
    have hj : embeddingUpNat.f (-n).toNat = -n := by simp; omega
    refine linearDual_X_hom_ext (neg_add_cancel n) fun x y ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [linearDualXEquiv_linearHomComplexPrecomp_f_apply,
      linearDualXEquiv_extendShiftIsoLinearDual_hom_f_apply _ _ _ _ _ (by omega) hi hj,
      linearDualXEquiv_extendShiftIsoLinearDual_hom_f_apply _ _ _ _ _ (by omega) hi hj,
      shiftFunctor_map_f', HomologicalComplex.extendMap_f _ _ hi,
      HomologicalComplex.extendMap_f _ _ hj]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply, hφ]
  · exact (isZero_extend_embeddingUpNat_X hL' (m := n + N) (by omega)).eq_of_src _ _

end CochainComplex
