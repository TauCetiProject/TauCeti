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
import TauCeti.AlgebraicTopology.CechNerve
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

/-- The projection to `S` of the Čech nerve of `p : T ⟶ S` in degree `0`. -/
private noncomputable abbrev cechBase : (Arrow.mk p).cechNerve _⦋0⦌ ⟶ S :=
  WidePullback.base fun _ : Fin 1 ↦ (Arrow.mk p).hom

/-- **Descent for sections along a surjection**: a section of `M` over the Čech nerve of `p` in
degree `0` whose restrictions along the two face maps agree comes from a unique section over `S`. -/
theorem existsUnique_map_cechNerve_base_eq [Epi p]
    {x : M.obj.obj (op ((Arrow.mk p).cechNerve _⦋0⦌))}
    (hx : M.obj.map ((Arrow.mk p).cechNerve.δ 0).op x =
      M.obj.map ((Arrow.mk p).cechNerve.δ 1).op x) :
    ∃! s : M.obj.obj (op S),
      M.obj.map (WidePullback.base fun _ : Fin 1 ↦ (Arrow.mk p).hom).op s = x := by
  have : Epi (Arrow.mk p).hom := ‹Epi p›
  -- The underlying condensed set of `M` has the same sections as `M`.
  refine Presieve.isSheafFor_singleton.1
    (((isSheaf_iff_isSheaf_of_type _ _).1 ((Condensed.forget R).obj M).property).isSheafFor _
      (generate_singleton_mem_coherentTopology (cechBase p))) x fun a b h ↦ ?_
  obtain ⟨l, rfl, rfl⟩ := (Arrow.mk p).exists_comp_cechNerve_δ_eq a b h
  -- `h` relates sections of the underlying condensed set; state the goal for sections of `M`.
  change M.obj.map (l ≫ _).op x = M.obj.map (l ≫ _).op x
  rw [op_comp, op_comp, M.obj.map_comp, M.obj.map_comp, ConcreteCategory.comp_apply, hx,
    ConcreteCategory.comp_apply]

variable (R) in
/-- The composite `R[T ×_S T] ⟶ R[T] ⟶ R[S]` vanishes. -/
private theorem d_comp_free_map_cechBase :
    (freeCechComplex R p).d 1 0 ≫ (free R).map (compHausToCondensed.map (cechBase p)) = 0 := by
  apply ((Arrow.mk p).cechNerve _⦋1⦌).freeModuleHomEquiv.injective
  rw [freeModuleHomEquiv_freeCechComplex_d_comp, map_zero, Fin.sum_univ_two]
  set x := freeModuleHomEquiv _ ((free R).map (compHausToCondensed.map (cechBase p)))
  have hx : x = ((free R).obj S.toCondensed).obj.map (cechBase p).op
      (S.freeModuleHomEquiv (𝟙 _)) := by
    rw [← freeModuleHomEquiv_comp, Category.comp_id]
  simp only [hx, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    Arrow.cechNerve_δ_comp_base]
  simp

/-- The map from the cokernel of `R[T ×_S T] ⟶ R[T]` to `R[S]`. -/
private noncomputable def freeCechComplexOpcyclesHom :
    (freeCechComplex R p).opcycles 0 ⟶ (free R).obj S.toCondensed :=
  (freeCechComplex R p).descOpcycles _ 1 (by simp) (d_comp_free_map_cechBase R p)

private theorem freeModuleHomEquiv_pOpcycles_comp (g : (free R).obj S.toCondensed ⟶ M) :
    freeModuleHomEquiv _
        ((freeCechComplex R p).pOpcycles 0 ≫ freeCechComplexOpcyclesHom p ≫ g) =
      M.obj.map (cechBase p).op (S.freeModuleHomEquiv g) := by
  rw [freeCechComplexOpcyclesHom, HomologicalComplex.p_descOpcycles_assoc, freeModuleHomEquiv_comp]

/-- For a surjection `p : T ⟶ S` of compact Hausdorff spaces, the cokernel of
`R[T ×_S T] ⟶ R[T]` is `R[S]`. -/
private theorem isIso_freeCechComplexOpcyclesHom [Epi p] :
    IsIso (freeCechComplexOpcyclesHom (R := R) p) := by
  have h {N : CondensedMod.{u} R} (f : (freeCechComplex R p).opcycles 0 ⟶ N) :
      ∃! s : N.obj.obj (op S), N.obj.map (cechBase p).op s =
        freeModuleHomEquiv _ ((freeCechComplex R p).pOpcycles 0 ≫ f) := by
    apply existsUnique_map_cechNerve_base_eq
    have := freeModuleHomEquiv_freeCechComplex_d_comp p 0 ((freeCechComplex R p).pOpcycles 0 ≫ f)
    rw [HomologicalComplex.d_pOpcycles_assoc, zero_comp, map_zero, Fin.sum_univ_two] at this
    simpa [← sub_eq_add_neg, sub_eq_zero] using this.symm
  refine isIso_of_coyoneda_map_bijective _ fun N ↦ ⟨fun g g' hg ↦ ?_, fun f ↦ ?_⟩
  · apply S.freeModuleHomEquiv.injective
    refine (h (freeCechComplexOpcyclesHom p ≫ g)).unique
      (freeModuleHomEquiv_pOpcycles_comp p g).symm ?_
    rw [← freeModuleHomEquiv_pOpcycles_comp]
    exact congrArg (fun φ ↦ freeModuleHomEquiv _ ((freeCechComplex R p).pOpcycles 0 ≫ φ)) hg.symm
  · obtain ⟨s, hs, -⟩ := h f
    refine ⟨S.freeModuleHomEquiv.symm s, ?_⟩
    rw [← cancel_epi ((freeCechComplex R p).pOpcycles 0)]
    apply (freeModuleHomEquiv _).injective
    rw [← hs]
    exact (freeModuleHomEquiv_pOpcycles_comp p _).trans (by simp)

variable (R) in
/-- For a surjection `p : T ⟶ S` of compact Hausdorff spaces, the cokernel of
`R[T ×_S T] ⟶ R[T]` is `R[S]`. Together with `CompHaus.exactAt_freeCechComplex` this says that
`freeCechComplex R p` is a left resolution of `R[S]`. -/
noncomputable def freeCechComplexOpcyclesIso [Epi p] :
    (freeCechComplex R p).opcycles 0 ≅ (free R).obj S.toCondensed :=
  have := isIso_freeCechComplexOpcyclesHom (R := R) p
  asIso (freeCechComplexOpcyclesHom p)

/-- The projection `R[T] ⟶ R[S]` through the cokernel of `R[T ×_S T] ⟶ R[T]` is the free map on
the projection of the Čech nerve to `S`. -/
@[reassoc (attr := simp)]
theorem pOpcycles_freeCechComplexOpcyclesIso_hom [Epi p] :
    (freeCechComplex R p).pOpcycles 0 ≫ (freeCechComplexOpcyclesIso R p).hom =
      (free R).map (compHausToCondensed.map
        (WidePullback.base fun _ : Fin 1 ↦ (Arrow.mk p).hom)) :=
  (freeCechComplex R p).p_descOpcycles _ 1 (by simp) (d_comp_free_map_cechBase R p)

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
        · -- The term in degree `0` is `R[T]`, which is projective.
          have : Projective (K.X 0) :=
            Projective.of_iso ((compHausToCondensed ⋙ free R).mapIso
              (Arrow.mk p).cechNerveZeroIso.symm) (T.projective_free_toCondensed R)
          exact Abelian.Ext.subsingleton_of_projective _ _ _
        · exact ih j (by lia) (hP (i + 1))
    exact (TauCeti.extAddEquivOfIso (CompHaus.freeCechComplexOpcyclesIso R p) (Iso.refl M)
      (n + 1)).toEquiv.symm.subsingleton

end CondensedMod
