/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.AB
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# K-flat complexes of flat modules

Over a commutative ring `R`, the stalk and bounded-above criteria specialize via `Module.Flat`.
A module in a single cohomological degree is K-flat precisely when it is flat
(`CochainComplex.isKFlat_single_iff_flat`), and any bounded-above cochain complex of flat
`R`-modules is K-flat (`CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat`).

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K).
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- A flat `R`-module placed in a single cohomological degree `n` is K-flat. -/
instance isKFlat_single_of_flat_moduleCat (M : ModuleCat.{u} R) [Module.Flat R M] (n : ℤ) :
    IsKFlat ((single (ModuleCat.{u} R) (.up ℤ) n).obj M) :=
  isKFlat_single_of_flat M n

open MonoidalCategory in
/-- A module concentrated in any cohomological degree is K-flat if and only if it is flat.
For the converse, apply tensor product to the cone resolution of a cokernel. Its cohomology
in degree `-1` detects whether tensoring preserves the original monomorphism. -/
theorem isKFlat_single_iff_flat (M : ModuleCat.{u} R) (n : ℤ) :
    IsKFlat ((single (ModuleCat.{u} R) (.up ℤ) n).obj M) ↔ Module.Flat R M := by
  refine ⟨fun hK ↦ ?_, fun _ ↦ isKFlat_single_of_flat_moduleCat M n⟩
  let T := tensorLeft M
  let G := T.mapHomologicalComplex (.up ℤ)
  have hG {A B : CochainComplex (ModuleCat.{u} R) ℤ} (π : A ⟶ B) (hπ : QuasiIso π) :
      QuasiIso (G.map π) := by
    have hc := (quasiIso_iff_acyclic_mappingCone π).mp hπ
    have ht := hK.acyclic_tensor (mappingCone π) hc
    have ha : (G.obj (mappingCone π)).Acyclic := by
      apply (acyclic_shift_iff _ (-n)).mp
      intro i
      exact ExactAt.of_iso (ht i)
        (((curriedTensor _).mapBifunctorSingleRowNatIso M n).app (mappingCone π))
    exact (quasiIso_iff_acyclic_mappingCone _).mpr fun i ↦
      ExactAt.of_iso (ha i) (mappingCone.mapHomologicalComplexIso π T)
  have : T.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    let S := single (ModuleCat.{u} R) (.up ℤ) 0
    have hs := (TauCeti.cokernelSequence_shortExact f).map_of_exact S
    have hπ := hG _ (mappingCone.quasiIso_descShortComplex hs)
    have hz : (G.obj (S.obj (Limits.cokernel f))).ExactAt (-1) :=
      ExactAt.of_iso (exactAt_single_obj (.up ℤ) 0 _ (-1) (by decide))
        ((singleMapHomologicalComplex T (.up ℤ) 0).app _).symm
    have he : (G.obj (mappingCone (S.map f))).ExactAt (-1) :=
      (quasiIsoAt_iff_exactAt' _ (-1) hz).mp (hπ.quasiIsoAt (-1))
    have hm := ((exactAt_mappingCone_iff (G.map (S.map f)) (-1)).mp
      (ExactAt.of_iso he (mappingCone.mapHomologicalComplexIso (S.map f) T))).2
    rw [neg_add_cancel] at hm
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
    let e : (S ⋙ G) ⋙ H ≅ T :=
      Functor.isoWhiskerRight (singleMapHomologicalComplex T (.up ℤ) 0) H ≪≫
        Functor.associator T S H ≪≫
        Functor.isoWhiskerLeft T (homologyFunctorSingleIso _ _ _) ≪≫ T.rightUnitor
    have : Mono (((S ⋙ G) ⋙ H).map f) := hm
    rw [← NatIso.naturality_1 e f]
    infer_instance
  exact (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).mpr
    (Functor.preservesFiniteLimits_of_preservesMonomorphisms T)

/-- A bounded-above cochain complex of flat `R`-modules is K-flat. -/
theorem isKFlat_of_boundedAbove_flat_moduleCat (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] (hP : ∀ n, Module.Flat R (P.X n)) : P.IsKFlat :=
  letI := hP
  isKFlat_of_boundedAbove_flat P b

end CochainComplex
