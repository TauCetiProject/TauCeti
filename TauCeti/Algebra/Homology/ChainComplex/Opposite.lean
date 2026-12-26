/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The regraded opposite of a chain complex

The opposite of a chain complex is a cochain complex in the opposite category. Read as a chain
complex along `n ↦ -n`, it has the opposite of `K₋ₙ` in degree `n`. This gives an equivalence
`ChainComplex.opEquivalence` between `(ChainComplex C ℤ)ᵒᵖ` and `ChainComplex Cᵒᵖ ℤ`, the
counterpart for chain complexes of Mathlib's `CochainComplex.opEquivalence`. It preserves and
reflects quasi-isomorphisms (`ChainComplex.quasiIsoAt_opEquivalence_map_iff`,
`ChainComplex.quasiIso_opEquivalence_map_iff`), and exchanges monomorphisms and epimorphisms on
homology (`ChainComplex.mono_homologyMap_opEquivalence_map_iff`).
-/

public section

open CategoryTheory Opposite Limits HomologicalComplex

namespace ChainComplex

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- The equivalence of categories `(ChainComplex C ℤ)ᵒᵖ ≌ ChainComplex Cᵒᵖ ℤ`, which sends `K` to
the complex with the opposite of `K₋ₙ` in degree `n`. Its body is exposed so that this holds
definitionally. -/
@[expose, implicit_reducible, simps! functor_obj_X functor_obj_d functor_map_f]
noncomputable def opEquivalence : (ChainComplex C ℤ)ᵒᵖ ≌ ChainComplex Cᵒᵖ ℤ :=
  (HomologicalComplex.opEquivalence C (.down ℤ)).trans (cochainComplexEquivalence Cᵒᵖ).symm

variable {C}

/-- The map of regraded opposite complexes induced by a chain map `f` is a quasi-isomorphism in
degree `i` if and only if `f` is one in degree `-i`. -/
@[simp]
theorem quasiIsoAt_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    QuasiIsoAt ((opEquivalence C).functor.map f.op) i ↔ QuasiIsoAt f (-i) := by
  rw [quasiIsoAt_iff' _ (i + 1) i (i - 1) (by simp) (by simp),
    quasiIsoAt_iff' _ (-(i - 1)) (-i) (-(i + 1)) (by simp; omega) (by simp; omega)]
  -- The first three-term complex is the opposite of the second with its terms reversed.
  exact ShortComplex.quasiIso_opMap_iff
    ((shortComplexFunctor' C _ (-(i - 1)) (-i) (-(i + 1))).map f)

/-- The map of regraded opposite complexes induced by a chain map `f` is a quasi-isomorphism if and
only if `f` is one. -/
@[simp]
theorem quasiIso_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) : QuasiIso ((opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  simp only [quasiIso_iff, quasiIsoAt_opEquivalence_map_iff]
  exact (Equiv.neg ℤ).forall_congr fun _ ↦ Iff.rfl

/-- The map of regraded opposite complexes induced by a chain map `f` is a monomorphism on homology
in degree `i` if and only if `f` is an epimorphism on homology in degree `-i`. -/
@[simp]
theorem mono_homologyMap_opEquivalence_map_iff [CategoryWithHomology C] {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (i : ℤ) :
    Mono (homologyMap ((opEquivalence C).functor.map f.op) i) ↔ Epi (homologyMap f (-i)) := by
  let φ := (shortComplexFunctor' C _ (-(i - 1)) (-i) (-(i + 1))).map f
  have h : Epi (homologyMap f (-i)) ↔ Epi (ShortComplex.homologyMap φ) :=
    (MorphismProperty.epimorphisms C).arrow_mk_iso_iff <|
      Arrow.isoMk (K.homologyIsoSc' _ _ _ (by simp; omega) (by simp; omega))
        (L.homologyIsoSc' _ _ _ (by simp; omega) (by simp; omega))
        (homologyMap_comp_homologyIsoSc'_hom ..).symm
  have h' : Mono (homologyMap ((opEquivalence C).functor.map f.op) i) ↔
      Mono (ShortComplex.homologyMap ((shortComplexFunctor' Cᵒᵖ _ (i + 1) i (i - 1)).map
        ((opEquivalence C).functor.map f.op))) :=
    (MorphismProperty.monomorphisms Cᵒᵖ).arrow_mk_iso_iff <|
      Arrow.isoMk (homologyIsoSc' _ (i + 1) i (i - 1) (by simp) (by simp))
        (homologyIsoSc' _ (i + 1) i (i - 1) (by simp) (by simp))
        (homologyMap_comp_homologyIsoSc'_hom ..).symm
  have hφ : Mono (ShortComplex.homologyMap (ShortComplex.opMap φ)) ↔
      Mono (ShortComplex.homologyMap φ).op :=
    (MorphismProperty.monomorphisms Cᵒᵖ).arrow_mk_iso_iff <|
      Arrow.isoMk (ShortComplex.homologyOpIso _) (ShortComplex.homologyOpIso _)
        (ShortComplex.homologyOpIso_hom_naturality φ).symm
  rw [h, h', ← op_mono_iff]
  -- The first three-term complex is the opposite of the second with its terms reversed.
  exact hφ

end ChainComplex
