/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Sites.Abelian

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.AlgebraicTopology.CechNerve
import TauCeti.AlgebraicTopology.ExtraDegeneracy
import TauCeti.CategoryTheory.Sites.FreeYoneda
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# The free sheaves on a Čech nerve form an exact complex

Let `X` be the Čech nerve of a morphism `f` of a category `C`, and let `L` be a functor from sets
to an abelian category, for instance the free module functor. Applying `L` to the sets of morphisms
into the objects `Xₙ` gives a simplicial presheaf `T ↦ L (T ⟶ Xₙ)`. Its alternating face map
complex is exact in positive degrees
(`CategoryTheory.Arrow.exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda`), because the
morphisms from a fixed object into a Čech nerve have an extra degeneracy. For a Grothendieck
topology for which sheafification is exact, the associated complex of sheaves is therefore exact in
positive degrees as well
(`CategoryTheory.Arrow.exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf`).

No covering hypothesis on `f` is needed in positive degrees. If `f` generates a covering sieve and
`L` is a left adjoint, then the cokernel of the last differential is the sheafification of
`T ↦ L (T ⟶ f.right)` (`CategoryTheory.Arrow.cechNervePresheafToSheafOpcyclesIso`), so the complex
of sheaves is a left resolution of that sheaf.

For free abelian sheaves on the members of a covering family, and without assuming that fibre
products exist, `CategoryTheory.PreZeroHypercover.exists_shortExact_cechFreeSheafπ` asserts the
existence of a resolution. Here the differential is the alternating sum of the face maps, and the
coefficients may live in a larger universe than the morphisms of `C`.

## References

* The Stacks Project, Cohomology on Sites, Lemma 21.9.4 (tag 03AT).
-/

public section

open CategoryTheory Limits Opposite AlgebraicTopology Simplicial

universe w v u v' u'

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] (f : Arrow C)
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom]
  {A : Type u'} [Category.{v'} A] [Abelian A] (L : Type (max w v) ⥤ A)

/-- For any functor `L` on sets, the presheaves `T ↦ L (T ⟶ Xₙ)` on the Čech nerve `X` of a
morphism form a complex which is exact in positive degrees. -/
theorem exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda (n : ℕ) :
    ((alternatingFaceMapComplex (Cᵒᵖ ⥤ A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_evaluation]
  intro T
  let X := f.cechNerve ⋙ uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L
  let F := (evaluation Cᵒᵖ A).obj T
  -- The values at `T` are `L` applied to the morphisms from `T` into the Čech nerve.
  have h : ((alternatingFaceMapComplex A).obj (X ⋙ F)).ExactAt (n + 1) :=
    ((AugmentedCechNerveMapsFrom.extraDegeneracy f T.unop).map
      (uliftFunctor.{w} ⋙ L)).exactAt_succ n
  -- The short complex of the evaluated complex is the evaluation of the short complex.
  exact (HomologicalComplex.exactAt_iff _ _).1 <|
    h.of_iso ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X).symm

variable (J : GrothendieckTopology C) [HasSheafify J A]

/-- For any functor `L` on sets, the sheafifications of the presheaves `T ↦ L (T ⟶ Xₙ)` on the
Čech nerve `X` of a morphism form a complex which is exact in positive degrees. -/
theorem exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf (n : ℕ) :
    ((alternatingFaceMapComplex (Sheaf J A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A)).ExactAt (n + 1) := by
  have := (f.exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda L n).map
    (presheafToSheaf J A)
  exact this.of_iso ((alternatingFaceMapComplexCompMapHomologicalComplexIso
    (presheafToSheaf J A)).app _)

/-- For any functor `F` to a preadditive category, the composite of the last differential of the
complex `F (Xₙ)` on the Čech nerve `X` of `f` with the projection to `F f.right` vanishes. -/
@[reassoc]
theorem alternatingFaceMapComplex_cechNerve_d_comp_map_base {D : Type*} [Category* D]
    [Preadditive D] (F : C ⥤ D) :
    ((alternatingFaceMapComplex D).obj (f.cechNerve ⋙ F)).d 1 0 ≫
      F.map (WidePullback.base fun _ : Fin 1 ↦ f.hom) = 0 := by
  have h (i : Fin 2) : SimplicialObject.δ (f.cechNerve ⋙ F) i ≫
      F.map (WidePullback.base fun _ : Fin 1 ↦ f.hom) =
        F.map (WidePullback.base fun _ : Fin 2 ↦ f.hom) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (f.cechNerve_δ_comp_base i))
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.sum_comp,
    Fin.sum_univ_two, Preadditive.zsmul_comp, Preadditive.zsmul_comp, h, h]
  simp

variable [L.IsLeftAdjoint] {J}

/-- If `f` generates a covering sieve and `L` is a left adjoint, then a morphism out of the
sheafification of `T ↦ L (T ⟶ X₀)`, with `X` the Čech nerve of `f`, which vanishes on the last
differential factors uniquely through the projection to `f.right`. By adjunction and the Yoneda
lemma, this is descent of sections along `f`. -/
private theorem existsUnique_map_cechNerve_base_comp_eq
    (hf : Sieve.generate (Presieve.singleton f.hom) ∈ J f.right) {N : Sheaf J A}
    (k : (uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A).obj
      (f.cechNerve _⦋0⦌) ⟶ N)
    (hk : ((alternatingFaceMapComplex _).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A)).d 1 0 ≫ k = 0) :
    ∃! l, (uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A).map
      (WidePullback.base fun _ : Fin 1 ↦ f.hom) ≫ l = k := by
  let F := uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A
  let b := WidePullback.base fun _ : Fin 1 ↦ f.hom
  let adj := Adjunction.ofIsLeftAdjoint L
  have : PreservesLimitsOfSize.{v, max u v} L.rightAdjoint := adj.rightAdjoint_preservesLimits
  -- The projection `b` also generates a covering sieve, since `f.hom` factors through it.
  have hb : Sieve.generate (Presieve.singleton b) ∈ J f.right :=
    J.superset_covering ((Sieve.generate_le_iff _ _).2 <| (Presieve.singleton_le_iff _).2
      ⟨_, f.cechNerveZeroIso.inv, b, Presieve.singleton_self b, by simp [b]⟩) hf
  -- The morphism `k` coequalizes the two faces.
  have hk' : F.map (f.cechNerve.δ 0) ≫ k = F.map (f.cechNerve.δ 1) ≫ k := by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.sum_comp,
      Fin.sum_univ_two] at hk
    simpa [F, ← sub_eq_add_neg, sub_eq_zero] using hk
  have hP := (isSheaf_iff_isSheaf_of_type _ _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (J := J) (F := L.rightAdjoint) N.obj N.property)
  obtain ⟨s, hs, hs'⟩ := hP.existsUnique_restriction_of_covering_singleton b hb
    f.isPullback_cechNerve_δ (adj.uliftFreeYonedaSectionsEquiv J _ N k) (by
      have := congrArg (adj.uliftFreeYonedaSectionsEquiv J _ N) hk'
      rwa [adj.uliftFreeYonedaSectionsEquiv_naturality_left,
        adj.uliftFreeYonedaSectionsEquiv_naturality_left] at this)
  refine ⟨(adj.uliftFreeYonedaSectionsEquiv J _ N).symm s,
    (adj.uliftFreeYonedaSectionsEquiv J _ N).injective ?_, fun l hl ↦ ?_⟩
  · rw [adj.uliftFreeYonedaSectionsEquiv_naturality_left, Equiv.apply_symm_apply]
    exact hs
  · rw [Equiv.eq_symm_apply]
    refine hs' _ ?_
    rw [← hl]
    exact (adj.uliftFreeYonedaSectionsEquiv_naturality_left J b N l).symm

/-- If `f` generates a covering sieve and `L` is a left adjoint, then the sheafification of
`T ↦ L (T ⟶ f.right)` is the cokernel of the last differential of the complex of sheaves on the
Čech nerve of `f`. -/
noncomputable def isColimitCechNervePresheafToSheaf
    (hf : Sieve.generate (Presieve.singleton f.hom) ∈ J f.right) :
    IsColimit (CokernelCofork.ofπ _ (f.alternatingFaceMapComplex_cechNerve_d_comp_map_base
      (uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A))) :=
  have key {N : Sheaf J A} := f.existsUnique_map_cechNerve_base_comp_eq L hf (N := N)
  CokernelCofork.IsColimit.ofπ _ _ (fun k hk ↦ (key k hk).choose)
    (fun k hk ↦ (key k hk).choose_spec.1) fun k hk l hl ↦ (key k hk).choose_spec.2 l hl

/-- If `f` generates a covering sieve and `L` is a left adjoint, then the cokernel of the last
differential of the complex of sheaves on the Čech nerve of `f` is the sheafification of
`T ↦ L (T ⟶ f.right)`. Together with
`CategoryTheory.Arrow.exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf` this says that
the complex is a left resolution of that sheaf. -/
noncomputable def cechNervePresheafToSheafOpcyclesIso
    (hf : Sieve.generate (Presieve.singleton f.hom) ∈ J f.right) :
    ((alternatingFaceMapComplex (Sheaf J A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A)).opcycles 0 ≅
      (uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A).obj
        f.right :=
  (HomologicalComplex.opcyclesIsCokernel _ 1 0 (by simp)).coconePointUniqueUpToIso
    (f.isColimitCechNervePresheafToSheaf L hf)

/-- The projection from degree `0` through the cokernel of the last differential is induced by the
projection of the Čech nerve to `f.right`. -/
@[reassoc (attr := simp)]
theorem pOpcycles_cechNervePresheafToSheafOpcyclesIso_hom
    (hf : Sieve.generate (Presieve.singleton f.hom) ∈ J f.right) :
    ((alternatingFaceMapComplex (Sheaf J A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A)).pOpcycles 0 ≫
      (f.cechNervePresheafToSheafOpcyclesIso L hf).hom =
      (uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A).map
        (WidePullback.base fun _ : Fin 1 ↦ f.hom) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (HomologicalComplex.opcyclesIsCokernel _ 1 0 (by simp))
    (f.isColimitCechNervePresheafToSheaf L hf) WalkingParallelPair.one

end CategoryTheory.Arrow
