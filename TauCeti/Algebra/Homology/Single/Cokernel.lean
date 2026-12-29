/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Presentations from augmented chain complexes

For a nonnegative chain complex augmented to `M`, an isomorphism on zeroth homology
identifies `M` with the cokernel of the first differential. No projectivity of the terms
or exactness in positive degrees is needed. This extracts presentations from resolutions
in categories where the resolving objects need not be projective.

Cokernel-preserving functors therefore preserve the degree-zero quasi-isomorphism of an
augmentation, even when they do not preserve exactness in positive degrees.

The presentation of `M` makes `K₁ ⟶ K₀ ⟶ M` exact and `K₀ ⟶ M` an epimorphism
(`ChainComplex.exact_f_zero_of_quasiIsoAt`, `ChainComplex.epi_f_zero_of_quasiIsoAt`), and an
augmentation which is a quasi-isomorphism in degree `n + 1` makes `K` exact there
(`ChainComplex.exact_succ_of_quasiIsoAt`). These are the chain counterparts of the results of
`TauCeti/Algebra/Homology/Single/Kernel.lean`. The epimorphism statement holds for complexes of any
shape and augmentations in any degree (`HomologicalComplex.epi_f_comp_singleObjXSelf_hom`).

The argument uses Mathlib's `ShortComplex.quasiIso_iff_of_zeros'`.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] {c : ComplexShape ι}
  [DecidableEq ι] {K : HomologicalComplex C c} {j : ι} {X : C}

/-- A morphism `π : K ⟶ X[j]` which is a quasi-isomorphism in degree `j` maps `Kⱼ` onto `X`. -/
lemma epi_f_comp_singleObjXSelf_hom (π : K ⟶ (single C c j).obj X) [K.HasHomology j]
    [QuasiIsoAt π j] : Epi (π.f j ≫ (singleObjXSelf c j X).hom) := by
  have h : K.homologyπ j ≫ homologyMap π j ≫ (singleObjHomologySelfIso c j X).hom =
      K.iCycles j ≫ π.f j ≫ (singleObjXSelf c j X).hom := by
    simp [singleObjCyclesSelfIso_hom]
  have : Epi (K.iCycles j ≫ π.f j ≫ (singleObjXSelf c j X).hom) := h ▸ inferInstance
  exact epi_of_epi (K.iCycles j) _

end HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- A morphism `π : K ⟶ M[0]` is a quasi-isomorphism in degree `0` exactly when `K₁ ⟶ K₀ ⟶ M` is
exact and `K₀ ⟶ M` is an epimorphism. -/
lemma quasiIsoAt_zero_iff_exact_and_epi_f_zero {K : ChainComplex C ℕ} {M : C}
    (π : K ⟶ (single₀ C).obj M) :
    QuasiIsoAt π 0 ↔ (ShortComplex.mk (K.d 1 0) (π.f 0)
      (by rw [← π.comm 1 0, single_obj_d, comp_zero])).Exact ∧ Epi (π.f 0) :=
  (quasiIsoAt₀_iff π).trans <| ShortComplex.quasiIso_iff_of_zeros'
    ((shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map π) (K.shape _ _ (by simp))
    (single_obj_d (ComplexShape.down ℕ) ..) (single_obj_d (ComplexShape.down ℕ) ..)

/-- An augmentation inducing an isomorphism on zeroth homology presents its target as the
cokernel of the first differential. Only the degree-zero quasi-isomorphism is needed. -/
noncomputable def isColimitCokernelCoforkOfQuasiIsoAt (K : ChainComplex C ℕ) {M : C}
    (π : K ⟶ (single₀ C).obj M) [QuasiIsoAt π 0] :
    IsColimit (CokernelCofork.ofπ (f := K.d 1 0) (π.f 0)
      (by rw [← π.comm 1 0, single_obj_d, comp_zero])) := by
  have h := (quasiIsoAt_zero_iff_exact_and_epi_f_zero π).1 inferInstance
  letI := h.2
  exact h.1.gIsCokernel

section

variable {K : ChainComplex C ℕ} {M : C} (π : K ⟶ (single₀ C).obj M)

/-- A quasi-isomorphism `π : K ⟶ M[0]` in degree `0` makes `K₁ ⟶ K₀ ⟶ M` exact. -/
lemma exact_f_zero_of_quasiIsoAt [QuasiIsoAt π 0] :
    (ShortComplex.mk (K.d 1 0) (π.f 0) (by rw [← π.comm 1 0, single_obj_d, comp_zero])).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (K.isColimitCokernelCoforkOfQuasiIsoAt π)

end

/-- A quasi-isomorphism `π : K ⟶ M[0]` in degree `0` maps `K₀` onto `M`. -/
instance epi_f_zero_of_quasiIsoAt {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {K : ChainComplex C ℕ} {M : C} (π : K ⟶ (single₀ C).obj M) [K.HasHomology 0]
    [QuasiIsoAt π 0] : Epi (π.f 0) :=
  (epi_comp_iff_of_isIso _ _).1 (epi_f_comp_singleObjXSelf_hom π)

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {K : ChainComplex C ℕ} {M : C} (π : K ⟶ (single₀ C).obj M) (n : ℕ) [K.HasHomology (n + 1)]
  [QuasiIsoAt π (n + 1)]

include π

/-- A morphism `π : K ⟶ M[0]` which is a quasi-isomorphism in a positive degree makes `K` exact
there. -/
lemma exactAt_succ_of_quasiIsoAt : K.ExactAt (n + 1) := by
  rw [← quasiIsoAt_iff_exactAt' π (n + 1) (exactAt_succ_single_obj _ _)]
  infer_instance

/-- A morphism `π : K ⟶ M[0]` which is a quasi-isomorphism in degree `n + 1` makes
`Kₙ₊₂ ⟶ Kₙ₊₁ ⟶ Kₙ` exact. -/
lemma exact_succ_of_quasiIsoAt :
    (ShortComplex.mk _ _ (K.d_comp_d (n + 2) (n + 1) n)).Exact :=
  (K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).1 (exactAt_succ_of_quasiIsoAt π n)

end

/-- A functor preserving the cokernel of the first differential preserves the degree-zero
quasi-isomorphism of an augmentation. The mapped augmentation may be any chain map with the
expected degree-zero component. No exactness in positive degrees is required. -/
lemma quasiIsoAt₀_of_map {D : Type*} [Category* D] [Abelian D]
    (K : ChainComplex C ℕ) {M : C} (π : K ⟶ (single₀ C).obj M) [QuasiIsoAt π 0]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (K.d 1 0) 0) F]
    (ρ : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K ⟶ (single₀ D).obj (F.obj M))
    (hρ : ρ.f 0 = F.map (π.f 0)) : QuasiIsoAt ρ 0 := by
  rw [quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
    (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).shape 0 0 (by simp))
    (single_obj_d (ComplexShape.down ℕ) ..) (single_obj_d (ComplexShape.down ℕ) ..)]
  have hcolim := CokernelCofork.mapIsColimit _ (K.isColimitCokernelCoforkOfQuasiIsoAt π) F
  -- Expose the short-complex constructor and mapped differential explicitly, so the
  -- cokernel presentation matches without unfolding the mapped complex implicitly.
  dsimp only [shortComplexFunctor', sc']
  simp only [Functor.mapHomologicalComplex_obj_d, hρ]
  exact (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mpr ⟨hcolim⟩

end ChainComplex
