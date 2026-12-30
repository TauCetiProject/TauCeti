/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Condensed.Free
public import TauCeti.Condensed.TopologicalModule

import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Condensed.CechNerve
import TauCeti.Topology.Category.CompHaus.CechNerve
import TauCeti.Topology.ContinuousMap.IteratedFiberProduct

/-!
# Condensed cohomology of compact Hausdorff and profinite spaces

Let `A` be a condensed `R`-module and let `S` be a compact Hausdorff space. The condensed cohomology
of `S` with coefficients in `A` is `Extⁿ(R[S], A)` in condensed `R`-modules. In degree `0` it is the
group of sections `A(S)` (`CondensedMod.extFreeZeroEquiv`), naturally in `S`
(`CondensedMod.extFreeZeroEquiv_mk₀_comp`) and in `A` (`CondensedMod.extFreeZeroEquiv_comp_mk₀`).

Specializing to a topological `R`-module `E` with associated condensed module
`condensedModOfTop R E`, degree-`0` cohomology is the group of continuous maps `S → E`
(`TauCeti.extCondensedModOfTopZeroEquiv`), naturally in `S`
(`TauCeti.extCondensedModOfTopZeroEquiv_mk₀_comp`). If `E` is a real Banach space, it
vanishes in positive degrees (`TauCeti.subsingleton_ext_condensedModOfTop_succ`).

For a discrete `R`-module `M`, the degree-`0` cohomology of a compact Hausdorff space `S` is the
group of locally constant maps `S → M` (`TauCeti.extLocallyConstantZeroEquiv`), naturally in `S`
(`TauCeti.extLocallyConstantZeroEquiv_mk₀_comp`) and in `M`
(`TauCeti.extLocallyConstantZeroEquiv_comp_mk₀`). If `S` is profinite (totally disconnected), the
condensed cohomology of `S` with coefficients in any discrete condensed `R`-module vanishes in
positive degrees (`CondensedMod.subsingleton_ext_succ_of_isDiscrete` and
`CondensedMod.subsingleton_ext_profinite_succ_of_isDiscrete`).

The scalars `R` need not be real numbers. For `R = ULift ℤ` and `E = ULift ℝ` this gives
`H⁰(S, ℝ) = C(S, ℝ)` and `Hⁿ(S, ℝ) = 0` for `n > 0`; for `R = ULift ℤ` and a discrete abelian group
`M` on a profinite set `S` it gives `H⁰(S, M) = C(S, M)` and `Hⁿ(S, M) = 0` for `n > 0`.

Both vanishing results follow from the exactness of the Čech complexes of continuous functions
(`TauCeti.IteratedFiberProduct.exists_coboundary_eq_norm_le` for Banach spaces, and
`TauCeti.IteratedFiberProduct.exists_coboundary_eq_of_discrete` for discrete groups over
zero-dimensional Hausdorff bases) by Cartan's criterion
(`CondensedMod.subsingleton_ext_free_of_cech`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture III, Theorems 3.2
  and 3.3.
-/

public section

universe w u

open CategoryTheory Limits Opposite Simplicial Condensed Abelian

namespace CondensedMod

variable {R : Type (u + 1)} [Ring R] [HasExt.{w} (CondensedMod.{u} R)]

/-- The condensed cohomology of a compact Hausdorff space `S` in degree `0` with coefficients in a
condensed `R`-module `A` is the group of sections `A(S)`. -/
noncomputable def extFreeZeroEquiv (A : CondensedMod.{u} R) (S : CompHaus.{u}) :
    Ext.{w} ((free R).obj S.toCondensed) A 0 ≃+ A.obj.obj (op S) :=
  Ext.addEquiv₀.trans S.freeModuleHomEquiv

/-- The section corresponding to a morphism `f : R[S] ⟶ A` is `S.freeModuleHomEquiv f`. -/
@[simp]
theorem extFreeZeroEquiv_mk₀ {A : CondensedMod.{u} R} {S : CompHaus.{u}}
    (f : (free R).obj S.toCondensed ⟶ A) :
    extFreeZeroEquiv A S (Ext.mk₀ f) = S.freeModuleHomEquiv f := by
  simp only [extFreeZeroEquiv, AddEquiv.trans_apply, Ext.addEquiv₀_mk₀]

/-- The class corresponding to a section `s : A(S)` is the morphism `R[S] ⟶ A` given by `s`. -/
theorem extFreeZeroEquiv_symm_apply {A : CondensedMod.{u} R} {S : CompHaus.{u}}
    (s : A.obj.obj (op S)) :
    (extFreeZeroEquiv A S).symm s = Ext.mk₀ (S.freeModuleHomEquiv.symm s) := by
  rw [AddEquiv.symm_apply_eq, extFreeZeroEquiv_mk₀, AddEquiv.apply_symm_apply]

/-- The identification of degree-`0` condensed cohomology with sections is natural in the space:
pullback along `f : S ⟶ T` is restriction along `f`. -/
theorem extFreeZeroEquiv_mk₀_comp {A : CondensedMod.{u} R} {S T : CompHaus.{u}} (f : S ⟶ T)
    (x : Ext.{w} ((free R).obj T.toCondensed) A 0) :
    extFreeZeroEquiv A S
        ((Ext.mk₀ ((free R).map (compHausToCondensed.map f))).comp x (zero_add 0)) =
      A.obj.map f.op (extFreeZeroEquiv A T x) := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀, extFreeZeroEquiv_mk₀, extFreeZeroEquiv_mk₀,
    CompHaus.freeModuleHomEquiv_comp]

/-- The identification of degree-`0` condensed cohomology with sections is natural in the
coefficients: postcomposition with `f : A ⟶ B` applies `f` on sections over `S`. -/
theorem extFreeZeroEquiv_comp_mk₀ {A B : CondensedMod.{u} R} {S : CompHaus.{u}}
    (x : Ext.{w} ((free R).obj S.toCondensed) A 0) (f : A ⟶ B) :
    extFreeZeroEquiv B S (x.comp (Ext.mk₀ f) (add_zero 0)) =
      f.hom.app (op S) (extFreeZeroEquiv A S x) := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀, extFreeZeroEquiv_mk₀, extFreeZeroEquiv_mk₀,
    CompHaus.freeModuleHomEquiv_postcomp]

end CondensedMod

namespace TauCeti

variable {R : Type (u + 1)} [Ring R] {E : Type (u + 1)}

section Topological

variable [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E]

/-- Under the homeomorphisms between the Čech nerve and the iterated fibre products of `p`, the
Čech differential of `condensedModOfTop R E` is the coboundary of continuous cochains. -/
private theorem coboundary_sectionsEquiv {T S : CompHaus.{u}} (p : T ⟶ S) (n : ℕ)
    (x : (condensedModOfTop R E).obj.obj (op ((Arrow.mk p).cechNerve _⦋n⦌))) :
    IteratedFiberProduct.coboundary p E n
        ((condensedModOfTopSectionsEquiv R E _ x).comp
          ⟨_, (CompHaus.cechNerveHomeomorph p n).symm.continuous⟩) =
      (condensedModOfTopSectionsEquiv R E _ (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (condensedModOfTop R E).obj.map ((Arrow.mk p).cechNerve.δ i).op x)).comp
          ⟨_, (CompHaus.cechNerveHomeomorph p (n + 1)).symm.continuous⟩ := by
  ext y
  simp [CompHaus.cechNerveHomeomorph_symm_face, -Arrow.cechNerve_obj]

variable (R E) in
/-- The condensed cohomology of `S` in degree `0` with coefficients in a topological module `E` is
the group of continuous maps `S → E`. -/
noncomputable def extCondensedModOfTopZeroEquiv [HasExt.{w} (CondensedMod.{u} R)]
    (S : CompHaus.{u}) :
    Ext.{w} ((free R).obj S.toCondensed) (condensedModOfTop R E) 0 ≃+ C(S, E) :=
  (CondensedMod.extFreeZeroEquiv (condensedModOfTop R E) S).trans
    (condensedModOfTopSectionsEquiv R E S).toAddEquiv

/-- The continuous map corresponding to a morphism `f : R[S] ⟶ E` is the section over `S`
corresponding to `f`. -/
@[simp]
theorem extCondensedModOfTopZeroEquiv_mk₀ [HasExt.{w} (CondensedMod.{u} R)] {S : CompHaus.{u}}
    (f : (free R).obj S.toCondensed ⟶ condensedModOfTop R E) :
    extCondensedModOfTopZeroEquiv R E S (Ext.mk₀ f) =
      condensedModOfTopSectionsEquiv R E S (S.freeModuleHomEquiv f) := by
  simp only [extCondensedModOfTopZeroEquiv, AddEquiv.trans_apply,
    CondensedMod.extFreeZeroEquiv_mk₀, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

/-- The class corresponding to a continuous map `g : S → E` is the morphism `R[S] ⟶ E` given by the
section `g` over `S`. -/
theorem extCondensedModOfTopZeroEquiv_symm_apply [HasExt.{w} (CondensedMod.{u} R)]
    {S : CompHaus.{u}} (g : C(S, E)) :
    (extCondensedModOfTopZeroEquiv R E S).symm g =
      Ext.mk₀ (S.freeModuleHomEquiv.symm ((condensedModOfTopSectionsEquiv R E S).symm g)) := by
  rw [AddEquiv.symm_apply_eq, extCondensedModOfTopZeroEquiv_mk₀, AddEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The identification of the condensed cohomology in degree `0` with continuous maps is natural
in the space: pullback along `f : S ⟶ T` is composition with `f`. -/
theorem extCondensedModOfTopZeroEquiv_mk₀_comp [HasExt.{w} (CondensedMod.{u} R)]
    {S T : CompHaus.{u}} (f : S ⟶ T)
    (x : Ext.{w} ((free R).obj T.toCondensed) (condensedModOfTop R E) 0) :
    extCondensedModOfTopZeroEquiv R E S
        ((Ext.mk₀ ((free R).map (compHausToCondensed.map f))).comp x (zero_add 0)) =
      (extCondensedModOfTopZeroEquiv R E T x).comp f.hom.hom := by
  simp only [extCondensedModOfTopZeroEquiv, AddEquiv.trans_apply,
    CondensedMod.extFreeZeroEquiv_mk₀_comp, LinearEquiv.coe_toAddEquiv]
  exact ContinuousMap.ext fun y ↦ condensedModOfTopSectionsEquiv_map_apply f _ y

/-- Transport exactness in degree `n + 1` of the continuous-cochain Čech complex on
`IteratedFiberProduct p` to the Čech complex of `condensedModOfTop R E`. -/
private theorem exists_sum_map_δ_eq_of_coboundary {T S : CompHaus.{u}} (p : T ⟶ S) (n : ℕ)
    (h : ∀ f : C(IteratedFiberProduct p (n + 2), E),
      IteratedFiberProduct.coboundary p E (n + 1) f = 0 →
      ∃ g : C(IteratedFiberProduct p (n + 1), E), IteratedFiberProduct.coboundary p E n g = f)
    (x : (condensedModOfTop R E).obj.obj (op ((Arrow.mk p).cechNerve _⦋n + 1⦌)))
    (hx : ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      (condensedModOfTop R E).obj.map ((Arrow.mk p).cechNerve.δ i).op x = 0) :
    ∃ y, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (condensedModOfTop R E).obj.map ((Arrow.mk p).cechNerve.δ i).op y = x := by
  let e (k : ℕ) := CompHaus.cechNerveHomeomorph p k
  let σ (k : ℕ) := condensedModOfTopSectionsEquiv R E ((Arrow.mk p).cechNerve _⦋k⦌)
  obtain ⟨g, hg⟩ := h ((σ (n + 1) x).comp ⟨_, (e (n + 1)).symm.continuous⟩) <| by
    refine (coboundary_sectionsEquiv p (n + 1) x).trans ?_
    rw [hx, map_zero, ContinuousMap.zero_comp]
  refine ⟨(σ n).symm (g.comp ⟨_, (e n).continuous⟩), (σ (n + 1)).injective ?_⟩
  refine (ContinuousMap.cancel_right (g := ⟨_, (e (n + 1)).symm.continuous⟩)
    (e (n + 1)).symm.surjective).1 ?_
  rw [← hg, ← coboundary_sectionsEquiv, LinearEquiv.apply_symm_apply, ContinuousMap.comp_assoc]
  exact congrArg _ (ContinuousMap.ext fun y ↦ congrArg g ((e n).apply_symm_apply y))

end Topological

section Banach

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module R E]
  [ContinuousConstSMul R E] [HasExt.{w} (CondensedMod.{u} R)]

/-- **The condensed cohomology of a compact Hausdorff space with coefficients in a real Banach
space vanishes in positive degrees.** -/
instance subsingleton_ext_condensedModOfTop_succ (S : CompHaus.{u}) (n : ℕ) :
    Subsingleton (Ext.{w} ((free R).obj S.toCondensed) (condensedModOfTop R E) (n + 1)) :=
  CondensedMod.subsingleton_ext_free_of_cech ⊤ (fun S _ ↦
    ⟨S.presentation, CompHaus.presentation.π S, inferInstance, fun _ ↦ trivial,
      fun k ↦ exists_sum_map_δ_eq_of_coboundary _ k fun _ hf ↦ by
        obtain ⟨g, hg, -⟩ := IteratedFiberProduct.exists_coboundary_eq_norm_le _ hf one_pos
        exact ⟨g, hg⟩⟩) trivial n

end Banach

section Discrete

variable [HasExt.{w} (CondensedMod.{u} R)]

variable (R) in
/-- The condensed cohomology of a compact Hausdorff space `S` in degree `0` with coefficients in a
discrete `R`-module `M` is the group of locally constant maps `S → M`. -/
noncomputable def extLocallyConstantZeroEquiv (M : ModuleCat.{u + 1} R) (S : CompHaus.{u}) :
    Ext.{w} ((free R).obj S.toCondensed) ((CondensedMod.LocallyConstant.functor R).obj M) 0 ≃+
      LocallyConstant S M :=
  (CondensedMod.extFreeZeroEquiv ((CondensedMod.LocallyConstant.functor R).obj M) S).trans
    (ModuleCat.locallyConstantSectionsEquiv M S).toAddEquiv

/-- The locally constant map corresponding to a morphism `f : R[S] ⟶ M` into a discrete module is
the section over `S` corresponding to `f`. -/
@[simp]
theorem extLocallyConstantZeroEquiv_mk₀ {M : ModuleCat.{u + 1} R} {S : CompHaus.{u}}
    (f : (free R).obj S.toCondensed ⟶ (CondensedMod.LocallyConstant.functor R).obj M) :
    extLocallyConstantZeroEquiv R M S (Ext.mk₀ f) =
      ModuleCat.locallyConstantSectionsEquiv M S (S.freeModuleHomEquiv f) := by
  simp only [extLocallyConstantZeroEquiv, AddEquiv.trans_apply,
    CondensedMod.extFreeZeroEquiv_mk₀, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

/-- The class corresponding to a locally constant map `g : S → M` is the morphism `R[S] ⟶ M` given
by the section `g` over `S`. -/
theorem extLocallyConstantZeroEquiv_symm_apply {M : ModuleCat.{u + 1} R} {S : CompHaus.{u}}
    (g : LocallyConstant S M) :
    (extLocallyConstantZeroEquiv R M S).symm g =
      Ext.mk₀ (S.freeModuleHomEquiv.symm
        ((ModuleCat.locallyConstantSectionsEquiv M S).symm g)) := by
  rw [AddEquiv.symm_apply_eq, extLocallyConstantZeroEquiv_mk₀, AddEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The identification of the degree-`0` condensed cohomology with locally constant maps is natural
in the space: pullback along `f : S ⟶ T` is precomposition with `f`. -/
theorem extLocallyConstantZeroEquiv_mk₀_comp {M : ModuleCat.{u + 1} R} {S T : CompHaus.{u}}
    (f : S ⟶ T)
    (x : Ext.{w} ((free R).obj T.toCondensed) ((CondensedMod.LocallyConstant.functor R).obj M) 0) :
    extLocallyConstantZeroEquiv R M S
        ((Ext.mk₀ ((free R).map (compHausToCondensed.map f))).comp x (zero_add 0)) =
      (extLocallyConstantZeroEquiv R M T x).comap f.hom.hom := by
  simp only [extLocallyConstantZeroEquiv, AddEquiv.trans_apply,
    CondensedMod.extFreeZeroEquiv_mk₀_comp, LinearEquiv.coe_toAddEquiv]
  exact LocallyConstant.ext fun y ↦ ModuleCat.locallyConstantSectionsEquiv_map_apply M f _ y

/-- The identification of the degree-`0` condensed cohomology with locally constant maps is natural
in the coefficients: postcomposition with `f : M ⟶ N` acts pointwise on locally constant maps. -/
theorem extLocallyConstantZeroEquiv_comp_mk₀ {M N : ModuleCat.{u + 1} R} {S : CompHaus.{u}}
    (x : Ext.{w} ((free R).obj S.toCondensed) ((CondensedMod.LocallyConstant.functor R).obj M) 0)
    (f : M ⟶ N) :
    extLocallyConstantZeroEquiv R N S
        (x.comp (Ext.mk₀ ((CondensedMod.LocallyConstant.functor R).map f)) (add_zero 0)) =
      (extLocallyConstantZeroEquiv R M S x).map f := by
  simp only [extLocallyConstantZeroEquiv, AddEquiv.trans_apply,
    CondensedMod.extFreeZeroEquiv_comp_mk₀, LinearEquiv.coe_toAddEquiv]
  exact LocallyConstant.ext fun y ↦ ModuleCat.locallyConstantSectionsEquiv_map_app_apply f S _ y

/-- Positive-degree condensed cohomology of a totally disconnected compact Hausdorff space with
coefficients in a discrete topological module vanishes. -/
private theorem subsingleton_ext_condensedModOfTop_succ_of_discrete [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [DiscreteTopology E]
    (S : CompHaus.{u}) [TotallyDisconnectedSpace S] (n : ℕ) :
    Subsingleton (Ext.{w} ((free R).obj S.toCondensed) (condensedModOfTop R E) (n + 1)) :=
  CondensedMod.subsingleton_ext_free_of_cech (fun S ↦ TotallyDisconnectedSpace S) (fun S _ ↦
    ⟨S.presentation, CompHaus.presentation.π S, inferInstance, fun k ↦
      (CompHaus.cechNerveHomeomorph (CompHaus.presentation.π S) k).symm.totallyDisconnectedSpace,
      fun k ↦ exists_sum_map_δ_eq_of_coboundary _ k fun _ hf ↦
        IteratedFiberProduct.exists_coboundary_eq_of_discrete _ hf⟩) inferInstance n

end Discrete

end TauCeti

namespace CondensedMod

variable {R : Type (u + 1)} [Ring R] [HasExt.{w} (CondensedMod.{u} R)]

/-- **The condensed cohomology of a totally disconnected compact Hausdorff space with coefficients
in any discrete condensed module vanishes in positive degrees.** -/
instance subsingleton_ext_succ_of_isDiscrete (A : CondensedMod.{u} R) [Condensed.IsDiscrete A]
    (S : CompHaus.{u}) [TotallyDisconnectedSpace S] (n : ℕ) :
    Subsingleton (Ext.{w} ((free R).obj S.toCondensed) A (n + 1)) := by
  obtain ⟨M, ⟨e⟩⟩ := Sheaf.IsConstant.mem_essImage (J := coherentTopology CompHaus) (F := A)
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have : ContinuousConstSMul R M := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have := TauCeti.subsingleton_ext_condensedModOfTop_succ_of_discrete (R := R) (E := M) S n
  exact (TauCeti.extAddEquivOfIso (Iso.refl _)
    (TauCeti.condensedModOfTopIsoLocallyConstant R M ≪≫
      (CondensedMod.LocallyConstant.functorIsoDiscrete R).app M ≪≫ e)
    (n + 1)).toEquiv.symm.subsingleton

/-- The condensed cohomology of a profinite space with coefficients in any discrete condensed module
vanishes in positive degrees. -/
instance subsingleton_ext_profinite_succ_of_isDiscrete (A : CondensedMod.{u} R)
    [Condensed.IsDiscrete A] (S : Profinite.{u}) (n : ℕ) :
    Subsingleton (Ext.{w} ((profiniteToCondensed ⋙ free R).obj S) A (n + 1)) :=
  -- `profiniteToCondensed` is by definition `profiniteToCompHaus ⋙ compHausToCondensed`, so
  -- `(profiniteToCondensed ⋙ free R).obj S` agrees definitionally with
  -- `(free R).obj (profiniteToCompHaus.obj S).toCondensed`.
  subsingleton_ext_succ_of_isDiscrete A (profiniteToCompHaus.obj S) n

end CondensedMod
