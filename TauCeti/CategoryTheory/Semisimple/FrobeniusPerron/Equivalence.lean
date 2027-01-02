/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Transfer

/-!
# Frobenius–Perron dimension and equivalence of fusion categories

A fully faithful strong monoidal functor preserves the dimensions of the simple objects in its
image. Its essential image is closed under subobjects, since the source is idempotent complete and
every monomorphism of a fusion category splits (`Functor.essImage_isClosedUnderSubobjects`), so it
induces an embedding of simple classes. Full faithfulness gives additivity, using uniqueness of
the preadditive structure in the presence of binary biproducts. The squared dimensions of the
remaining simple classes contribute strictly positively to the target's global dimension.
Equality therefore forces the functor to be an equivalence, since every target object decomposes
as a finite biproduct of simples.

This is the fusion case of EGNO, *Tensor Categories*, Proposition 6.3.3.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open scoped BigOperators

namespace CategoryTheory.Functor

universe wK wC wD vC vD uC uD

variable (k : Type wK) [Field k] [IsAlgClosed k]
  {C : Type uC} [Category.{vC} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [CategoryTheory.Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{wC} C] [Fintype (SimpleClasses C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [RigidCategory D] [CategoryTheory.Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Fintype (SimpleClasses D)]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]

omit [Fintype (SimpleClasses D)] in
variable [Finite (SimpleClasses D)] in
private theorem frobeniusPerronGlobalDim_eq_sum_image :
    frobeniusPerronGlobalDim.{wC} k C =
      ∑ S ∈ Finset.univ.map F.simpleClassesEmbedding, frobeniusPerronDim.{wD} k S.repr ^ 2 := by
  have := F.additive_of_full_faithful
  rw [frobeniusPerronGlobalDim_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [frobeniusPerronDim_eq_of_iso k (F.simpleClassesEmbeddingReprIso S),
    F.frobeniusPerronDim_obj]

include F in
/-- A fully faithful strong monoidal functor gives a weak inequality of global
Frobenius–Perron dimensions. -/
theorem frobeniusPerronGlobalDim_le :
    frobeniusPerronGlobalDim.{wC} k C ≤ frobeniusPerronGlobalDim.{wD} k D := by
  rw [frobeniusPerronGlobalDim_eq_sum_image k F, frobeniusPerronGlobalDim_def k (C := D)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ ↦ sq_nonneg _

/-- A simple class outside the image forces strict inequality of global Frobenius–Perron
dimensions. -/
theorem frobeniusPerronGlobalDim_lt_of_notMem_range (T : SimpleClasses D)
    (hT : T ∉ Set.range F.simpleClassesEmbedding) :
    frobeniusPerronGlobalDim.{wC} k C < frobeniusPerronGlobalDim.{wD} k D := by
  rw [frobeniusPerronGlobalDim_eq_sum_image k F, frobeniusPerronGlobalDim_def k (C := D)]
  refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ T) ?_ ?_ ?_
  · simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hT
  · exact pow_pos (frobeniusPerronDim_pos_of_simple k T.repr) _
  · exact fun S _ _ ↦ sq_nonneg _

/-- Equal global Frobenius–Perron dimensions imply essential surjectivity of a fully faithful
strong monoidal functor between fusion categories. -/
theorem essSurj_of_frobeniusPerronGlobalDim_eq
    (h : frobeniusPerronGlobalDim.{wC} k C = frobeniusPerronGlobalDim.{wD} k D) : F.EssSurj := by
  have := F.additive_of_full_faithful
  have := Abelian.hasFiniteBiproducts (C := C)
  have := Abelian.hasFiniteBiproducts (C := D)
  have := hasBinaryBiproducts_of_finite_biproducts C
  have := hasBinaryBiproducts_of_finite_biproducts D
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  apply F.essSurj_of_simple_mem_essImage IsFiniteSemisimpleCategory.isSemisimpleObject
  intro Y hY
  have hmem : SimpleClasses.classOf Y ∈ Set.range F.simpleClassesEmbedding := by
    by_contra hn
    exact (F.frobeniusPerronGlobalDim_lt_of_notMem_range k _ hn).ne h
  obtain ⟨S, hS⟩ := hmem
  exact ⟨S.repr, ⟨(F.simpleClassesEmbeddingReprIso S).symm ≪≫
    eqToIso (congrArg SimpleClasses.repr hS) ≪≫ SimpleClasses.classOfReprIso Y⟩⟩

/-- A fully faithful strong monoidal functor between fusion categories of equal global
Frobenius–Perron dimension is an equivalence. -/
theorem isEquivalence_of_frobeniusPerronGlobalDim_eq
    (h : frobeniusPerronGlobalDim.{wC} k C = frobeniusPerronGlobalDim.{wD} k D) : F.IsEquivalence :=
  { essSurj := F.essSurj_of_frobeniusPerronGlobalDim_eq k h }

omit [F.Full] [F.Faithful] in
/-- A strong monoidal equivalence of fusion categories preserves global
Frobenius–Perron dimension. -/
theorem frobeniusPerronGlobalDim_eq_of_isEquivalence [F.IsEquivalence] :
    frobeniusPerronGlobalDim.{wC} k C = frobeniusPerronGlobalDim.{wD} k D := by
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let := F.asEquivalence.inverseMonoidal
  exact le_antisymm (F.frobeniusPerronGlobalDim_le k)
    (F.asEquivalence.inverse.frobeniusPerronGlobalDim_le k)

/-- A fully faithful strong monoidal functor between fusion categories is an equivalence
exactly when its source and target have equal global Frobenius–Perron dimensions. -/
theorem frobeniusPerronGlobalDim_eq_iff_isEquivalence :
    frobeniusPerronGlobalDim.{wC} k C = frobeniusPerronGlobalDim.{wD} k D ↔ F.IsEquivalence :=
  ⟨F.isEquivalence_of_frobeniusPerronGlobalDim_eq k,
    fun h ↦ let := h; F.frobeniusPerronGlobalDim_eq_of_isEquivalence k⟩

end CategoryTheory.Functor
