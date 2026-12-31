/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Topology.Category.Stonean.Basic
public import TauCeti.Condensed.Free

import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import TauCeti.Algebra.Homology.Ext.ChainResolution
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.AlgebraicTopology.CechNerve.Basic
import TauCeti.CategoryTheory.Sites.CechNerve
import TauCeti.Condensed.Projective

/-!
# Condensed cohomology of compact Hausdorff spaces from Čech nerves

For a condensed `R`-module `M` and a compact Hausdorff space `S`, the condensed cohomology
`Hⁿ(S, M)` is `Extⁿ(R[S], M)`, where `R[S]` is the free condensed `R`-module on `S`; in degree `0`
this is `M(S)` by `CompHaus.freeModuleHomEquiv`. This file computes it from Čech complexes.

Let `p : T ⟶ S` be a surjection of compact Hausdorff spaces with Čech nerve `Tₙ = T ×_S ⋯ ×_S T`.
The free condensed modules `R[Tₙ]` form a chain complex `CompHaus.freeCechComplex R p` which is a
left resolution of `R[S]`: it is exact in positive degrees (`CompHaus.exactAt_freeCechComplex`), and
the cokernel of its last differential is `R[S]` (`CompHaus.freeCechComplexOpcyclesIso`). Under the
identification of maps out of `R[Tₙ]` with sections over `Tₙ`, its dual with values in `M` is the
Čech complex of `M` (`CompHaus.freeModuleHomEquiv_freeCechComplex_d_comp`).

If `T` is extremally disconnected, then `R[T]` is projective. By induction on the degree, the
positive-degree cohomology of `M` vanishes on a class of compact Hausdorff spaces as soon as every
`S` in the class has a surjection `T ⟶ S` from an extremally disconnected space whose Čech nerve
stays in the class and for which the Čech complex of `M` is exact in positive degrees
(`CondensedMod.subsingleton_ext_free_of_cech`). This is Cartan's criterion.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture III.
* The Stacks Project, Cohomology on Sites, Lemma 21.10.9 (tag 03F9), for Cartan's criterion on a
  general site.
-/

public section

universe w u

open CategoryTheory Limits Opposite Condensed AlgebraicTopology Simplicial

namespace CompHaus

/-- A surjection of compact Hausdorff spaces generates a covering sieve for the coherent
topology. -/
theorem generate_singleton_mem_coherentTopology {T S : CompHaus.{u}} (p : T ⟶ S) [Epi p] :
    Sieve.generate (Presieve.singleton p) ∈ coherentTopology CompHaus.{u} S := by
  have : EffectiveEpi p := ((effectiveEpi_tfae p).out 1 2).2 ‹_›
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ p, inferInstance, fun _ ↦
      Sieve.le_generate _ _ _ (Presieve.singleton_self p)⟩

variable (R : Type (u + 1)) [Ring R] {T S : CompHaus.{u}} (p : T ⟶ S)

/-- The complex `⋯ ⟶ R[T ×_S T] ⟶ R[T]` of free condensed `R`-modules on the Čech nerve of a map
`p : T ⟶ S` of compact Hausdorff spaces. -/
noncomputable abbrev freeCechComplex : ChainComplex (CondensedMod.{u} R) ℕ :=
  (alternatingFaceMapComplex _).obj ((Arrow.mk p).cechNerve ⋙ compHausToCondensed ⋙ free R)

/-- The complex of free condensed modules on a Čech nerve is exact in positive degrees. -/
theorem exactAt_freeCechComplex (n : ℕ) : (freeCechComplex R p).ExactAt (n + 1) :=
  -- By definition, `R[S]` is the sheafification of the presheaf of free modules on maps to `S`.
  (Arrow.mk p).exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf
    (ModuleCat.free R) (coherentTopology CompHaus.{u}) n

variable {R} {M : CondensedMod.{u} R}

/-- In terms of sections, precomposition with the differential of `freeCechComplex R p` is the
Čech differential: the alternating sum of the restrictions along the face maps. -/
theorem freeModuleHomEquiv_freeCechComplex_d_comp (n : ℕ) (f : (freeCechComplex R p).X n ⟶ M) :
    ((Arrow.mk p).cechNerve _⦋n + 1⦌).freeModuleHomEquiv ((freeCechComplex R p).d (n + 1) n ≫ f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • M.obj.map ((Arrow.mk p).cechNerve.δ i).op
        (((Arrow.mk p).cechNerve _⦋n⦌).freeModuleHomEquiv f) := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.sum_comp,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, map_zsmul]
  exact congrArg _ (freeModuleHomEquiv_comp ((Arrow.mk p).cechNerve.δ i) f)

variable (R) in
/-- For a surjection `p : T ⟶ S` of compact Hausdorff spaces, the cokernel of
`R[T ×_S T] ⟶ R[T]` is `R[S]`. Together with `CompHaus.exactAt_freeCechComplex` this says that
`freeCechComplex R p` is a left resolution of `R[S]`. -/
noncomputable def freeCechComplexOpcyclesIso [Epi p] :
    (freeCechComplex R p).opcycles 0 ≅ (free R).obj S.toCondensed :=
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  -- As above, `R[S]` is the sheafification of the presheaf of free modules on maps to `S`.
  (Arrow.mk p).cechNervePresheafToSheafOpcyclesIso (ModuleCat.free R)
    (generate_singleton_mem_coherentTopology p)

/-- The projection `R[T] ⟶ R[S]` through the cokernel of `R[T ×_S T] ⟶ R[T]` is the free map on
the projection of the Čech nerve to `S`. -/
@[reassoc (attr := simp)]
theorem pOpcycles_freeCechComplexOpcyclesIso_hom [Epi p] :
    (freeCechComplex R p).pOpcycles 0 ≫ (freeCechComplexOpcyclesIso R p).hom =
      (free R).map (compHausToCondensed.map
        (WidePullback.base fun _ : Fin 1 ↦ (Arrow.mk p).hom)) :=
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  (Arrow.mk p).pOpcycles_cechNervePresheafToSheafOpcyclesIso_hom (ModuleCat.free R)
    (generate_singleton_mem_coherentTopology p)

end CompHaus

namespace CondensedMod

variable {R : Type (u + 1)} [Ring R] [HasExt.{w} (CondensedMod.{u} R)] {M : CondensedMod.{u} R}

/-- **Cartan's criterion for condensed cohomology.** Let `P` be a class of compact Hausdorff spaces
such that every `S` in `P` has a surjection `T ⟶ S` from an extremally disconnected space whose
Čech nerve has terms in `P` and for which the Čech complex of `M` is exact in positive degrees. Then
the condensed cohomology `Extⁿ⁺¹(R[S], M)` vanishes for all `S` in `P`. -/
theorem subsingleton_ext_free_of_cech (P : ObjectProperty CompHaus.{u})
    (hP : ∀ S, P S → ∃ (T : Stonean.{u}) (p : T.compHaus ⟶ S), Epi p ∧
      (∀ n, P ((Arrow.mk p).cechNerve _⦋n⦌)) ∧
      ∀ (n : ℕ) (x : M.obj.obj (op ((Arrow.mk p).cechNerve _⦋n + 1⦌))),
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • M.obj.map ((Arrow.mk p).cechNerve.δ i).op x = 0 →
        ∃ y, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          M.obj.map ((Arrow.mk p).cechNerve.δ i).op y = x)
    {S : CompHaus.{u}} (hS : P S) (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} ((free R).obj S.toCondensed) M (n + 1)) := by
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨T, p, _, hP, hM⟩ := hP S hS
    let K := CompHaus.freeCechComplex R p
    have : Subsingleton (Abelian.Ext.{w} (K.opcycles 0) M (n + 1)) := by
      refine K.subsingleton_ext_opcycles_of_exactAt (CompHaus.exactAt_freeCechComplex R p)
        (fun k f hf ↦ ?_) 0 fun i j hij ↦ ?_
      · obtain ⟨y, hy⟩ := hM k (CompHaus.freeModuleHomEquiv _ f) <| by
          rw [← CompHaus.freeModuleHomEquiv_freeCechComplex_d_comp, hf, map_zero]
        refine ⟨(CompHaus.freeModuleHomEquiv _).symm y,
          (CompHaus.freeModuleHomEquiv _).injective ?_⟩
        rw [CompHaus.freeModuleHomEquiv_freeCechComplex_d_comp, AddEquiv.apply_symm_apply, hy]
      · rw [zero_add]
        rcases i with - | i
        · -- The term in degree `0` is `R[T]`, which is projective. By definition, `K.X 0` is the
          -- free module on the Čech nerve in degree `0`, and `T.toCondensed` is
          -- `T.compHaus.toCondensed`.
          have : Projective (K.X 0) :=
            Projective.of_iso ((compHausToCondensed ⋙ free R).mapIso
              (Arrow.mk p).cechNerveZeroIso.symm) (T.projective_free_toCondensed R)
          exact Abelian.Ext.subsingleton_of_projective _ _ _
        · exact ih j (by lia) (hP (i + 1))
    exact (TauCeti.extAddEquivOfIso (CompHaus.freeCechComplexOpcyclesIso R p) (Iso.refl M)
      (n + 1)).toEquiv.symm.subsingleton

end CondensedMod
