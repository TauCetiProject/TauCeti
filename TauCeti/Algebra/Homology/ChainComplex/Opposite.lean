/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective

/-!
# The regraded opposite of a chain complex

The opposite of a chain complex is a cochain complex in the opposite category. Read as a chain
complex along `n ↦ -n`, it has the opposite of `K₋ₙ` in degree `n`. This gives an equivalence
`ChainComplex.opEquivalence` between `(ChainComplex C ℤ)ᵒᵖ` and `ChainComplex Cᵒᵖ ℤ`, the
counterpart for chain complexes of Mathlib's `CochainComplex.opEquivalence`. The homology of the
regraded opposite of `K` in degree `n` is the opposite of `H₋ₙ(K)`, naturally in `K`
(`ChainComplex.opEquivalenceHomologyIso`). So the equivalence preserves and
reflects quasi-isomorphisms (`ChainComplex.quasiIsoAt_opEquivalence_map_iff`,
`ChainComplex.quasiIso_opEquivalence_map_iff`), and exchanges monomorphisms and epimorphisms on
homology (`ChainComplex.mono_homologyMap_opEquivalence_map_iff`,
`ChainComplex.epi_homologyMap_opEquivalence_map_iff`).
-/

public section

open CategoryTheory Opposite Limits HomologicalComplex ComplexShape

namespace ChainComplex

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- The equivalence of categories `(ChainComplex C ℤ)ᵒᵖ ≌ ChainComplex Cᵒᵖ ℤ`, which sends `K` to
the complex with the opposite of `K₋ₙ` in degree `n`. Its body is exposed so that this holds
definitionally. -/
@[expose, implicit_reducible, simps! functor_obj_X functor_obj_d functor_map_f]
noncomputable def opEquivalence : (ChainComplex C ℤ)ᵒᵖ ≌ ChainComplex Cᵒᵖ ℤ :=
  (HomologicalComplex.opEquivalence C (.down ℤ)).trans (cochainComplexEquivalence Cᵒᵖ).symm

variable {C}

/-- The homology of the regraded opposite of `K` in degree `i` is the opposite of the homology of
`K` in degree `-i`: the regraded opposite is the restriction of the cochain complex `K.op` along
`n ↦ -n`, and this is the comparison for restrictions followed by `HomologicalComplex.homologyOp`.
-/
noncomputable def opEquivalenceHomologyIso [CategoryWithHomology C] (K : ChainComplex C ℤ)
    (i : ℤ) :
    ((opEquivalence C).functor.obj (op K)).homology i ≅ op (K.homology (-i)) :=
  -- The regraded opposite is by definition the restriction of the opposite along `n ↦ -n`.
  K.op.restrictionHomologyIsoOfSurjective embeddingDownIntUpInt neg_surjective i (-i) rfl ≪≫
    K.homologyOp (-i)

/-- Under `opEquivalenceHomologyIso`, the map of regraded opposite complexes induced by a chain map
`f` is the opposite of the map induced by `f` on homology. -/
@[reassoc]
theorem opEquivalenceHomologyIso_hom_naturality [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    homologyMap ((opEquivalence C).functor.map f.op) i ≫ (opEquivalenceHomologyIso K i).hom =
      (opEquivalenceHomologyIso L i).hom ≫ (homologyMap f (-i)).op := by
  have h := homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    embeddingDownIntUpInt neg_surjective ((opFunctor C (.down ℤ)).map f.op) i (-i) rfl =≫
      (K.homologyOp (-i)).hom
  rw [Category.assoc, Category.assoc, homologyOp_hom_naturality] at h
  rw [opEquivalenceHomologyIso, opEquivalenceHomologyIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc]
  -- The map of regraded opposites is by definition the restriction of the opposite of `f`.
  exact h

/-- `opEquivalenceHomologyIso_hom_naturality` as an isomorphism of arrows. -/
private noncomputable def homologyMapOpEquivalenceIso [CategoryWithHomology C]
    {K L : ChainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    Arrow.mk (homologyMap ((opEquivalence C).functor.map f.op) i) ≅
      Arrow.mk (homologyMap f (-i)).op :=
  Arrow.isoMk (opEquivalenceHomologyIso L i) (opEquivalenceHomologyIso K i)
    (opEquivalenceHomologyIso_hom_naturality f i).symm

/-- The map of regraded opposite complexes induced by a chain map `f` is a monomorphism on homology
in degree `i` if and only if `f` is an epimorphism on homology in degree `-i`. -/
@[simp]
theorem mono_homologyMap_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    Mono (homologyMap ((opEquivalence C).functor.map f.op) i) ↔ Epi (homologyMap f (-i)) :=
  ((MorphismProperty.monomorphisms Cᵒᵖ).arrow_mk_iso_iff (homologyMapOpEquivalenceIso f i)).trans
    (op_mono_iff _)

/-- The map of regraded opposite complexes induced by a chain map `f` is an epimorphism on homology
in degree `i` if and only if `f` is a monomorphism on homology in degree `-i`. -/
@[simp]
theorem epi_homologyMap_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    Epi (homologyMap ((opEquivalence C).functor.map f.op) i) ↔ Mono (homologyMap f (-i)) :=
  ((MorphismProperty.epimorphisms Cᵒᵖ).arrow_mk_iso_iff (homologyMapOpEquivalenceIso f i)).trans
    (op_epi_iff _)

/-- The map of regraded opposite complexes induced by a chain map `f` is a quasi-isomorphism in
degree `i` if and only if `f` is one in degree `-i`. -/
@[simp]
theorem quasiIsoAt_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    QuasiIsoAt ((opEquivalence C).functor.map f.op) i ↔ QuasiIsoAt f (-i) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  exact ((MorphismProperty.isomorphisms Cᵒᵖ).arrow_mk_iso_iff
    (homologyMapOpEquivalenceIso f i)).trans (isIso_op_iff _)

/-- The map of regraded opposite complexes induced by a chain map `f` is a quasi-isomorphism if and
only if `f` is one. -/
@[simp]
theorem quasiIso_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) : QuasiIso ((opEquivalence C).functor.map f.op) ↔ QuasiIso f :=
  -- The regraded opposite is by definition the restriction of the opposite along `n ↦ -n`.
  (quasiIso_restrictionMap_iff_of_surjective embeddingDownIntUpInt neg_surjective
    ((opFunctor C (.down ℤ)).map f.op)).trans (quasiIso_opFunctor_map_iff f)

end ChainComplex
