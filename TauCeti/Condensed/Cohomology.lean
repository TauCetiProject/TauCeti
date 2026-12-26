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
# Condensed cohomology of compact Hausdorff spaces with Banach space coefficients

Let `E` be a topological module over a ring `R`, with associated condensed module
`condensedModOfTop R E`, and let `S` be a compact Hausdorff space. The condensed cohomology of `S`
with coefficients in `E` is `Extⁿ(R[S], E)` in condensed `R`-modules. In degree `0` it is the group
of continuous maps `S → E` (`TauCeti.extCondensedModOfTopZeroEquiv`), naturally in `S`
(`TauCeti.extCondensedModOfTopZeroEquiv_mk₀_comp`). If `E` is a real Banach space, it
vanishes in positive degrees (`TauCeti.subsingleton_ext_condensedModOfTop_succ`).

The scalars `R` need not be real numbers. For `R = ULift ℤ` and `E = ULift ℝ` this is the
computation of the cohomology of `S` with real coefficients in condensed abelian groups:
`H⁰(S, ℝ) = C(S, ℝ)` and `Hⁿ(S, ℝ) = 0` for `n > 0`.

The vanishing is a consequence of the exactness of the Čech complexes of continuous functions with
values in `E` (`TauCeti.IteratedFiberProduct.exists_coboundary_eq_norm_le`) by Cartan's criterion
(`CondensedMod.subsingleton_ext_free_of_cech`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture III, Theorem 3.3.
-/

public section

universe w u

open CategoryTheory Limits Opposite Simplicial Condensed Abelian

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
  (Ext.addEquiv₀.trans S.freeModuleHomEquiv).trans
    (condensedModOfTopSectionsEquiv R E S).toAddEquiv

/-- The continuous map corresponding to a morphism `f : R[S] ⟶ E` is the section over `S`
corresponding to `f`. -/
@[simp]
theorem extCondensedModOfTopZeroEquiv_mk₀ [HasExt.{w} (CondensedMod.{u} R)] {S : CompHaus.{u}}
    (f : (free R).obj S.toCondensed ⟶ condensedModOfTop R E) :
    extCondensedModOfTopZeroEquiv R E S (Ext.mk₀ f) =
      condensedModOfTopSectionsEquiv R E S (S.freeModuleHomEquiv f) := by
  simp only [extCondensedModOfTopZeroEquiv, AddEquiv.trans_apply, Ext.addEquiv₀_mk₀,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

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
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀, extCondensedModOfTopZeroEquiv_mk₀, extCondensedModOfTopZeroEquiv_mk₀,
    CompHaus.freeModuleHomEquiv_comp]
  exact ContinuousMap.ext fun y ↦ condensedModOfTopSectionsEquiv_map_apply f _ y

end Topological

section Banach

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module R E]
  [ContinuousConstSMul R E] [HasExt.{w} (CondensedMod.{u} R)]

omit [HasExt.{w} (CondensedMod.{u} R)] in
/-- The Čech complex of the condensed module of a Banach space for a map of compact Hausdorff
spaces is exact in positive degrees. -/
private theorem exists_sum_map_δ_eq {T S : CompHaus.{u}} (p : T ⟶ S) (n : ℕ)
    (x : (condensedModOfTop R E).obj.obj (op ((Arrow.mk p).cechNerve _⦋n + 1⦌)))
    (hx : ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      (condensedModOfTop R E).obj.map ((Arrow.mk p).cechNerve.δ i).op x = 0) :
    ∃ y, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (condensedModOfTop R E).obj.map ((Arrow.mk p).cechNerve.δ i).op y = x := by
  let e (k : ℕ) := CompHaus.cechNerveHomeomorph p k
  let σ (k : ℕ) := condensedModOfTopSectionsEquiv R E ((Arrow.mk p).cechNerve _⦋k⦌)
  -- The cocycle `x`, as a cochain on the iterated fibre product, is a coboundary.
  obtain ⟨g, hg, -⟩ := IteratedFiberProduct.exists_coboundary_eq_norm_le p.hom.hom
    (f := (σ (n + 1) x).comp ⟨_, (e (n + 1)).symm.continuous⟩) (by
      refine (coboundary_sectionsEquiv p (n + 1) x).trans ?_
      rw [hx, map_zero, ContinuousMap.zero_comp]) one_pos
  refine ⟨(σ n).symm (g.comp ⟨_, (e n).continuous⟩), (σ (n + 1)).injective ?_⟩
  refine (ContinuousMap.cancel_right (g := ⟨_, (e (n + 1)).symm.continuous⟩)
    (e (n + 1)).symm.surjective).1 ?_
  rw [← hg, ← coboundary_sectionsEquiv, LinearEquiv.apply_symm_apply, ContinuousMap.comp_assoc]
  exact congrArg _ (ContinuousMap.ext fun y ↦ congrArg g ((e n).apply_symm_apply y))

/-- **The condensed cohomology of a compact Hausdorff space with coefficients in a real Banach
space vanishes in positive degrees.** -/
instance subsingleton_ext_condensedModOfTop_succ (S : CompHaus.{u}) (n : ℕ) :
    Subsingleton (Ext.{w} ((free R).obj S.toCondensed) (condensedModOfTop R E) (n + 1)) :=
  CondensedMod.subsingleton_ext_free_of_cech ⊤ (fun S _ ↦
    ⟨S.presentation, CompHaus.presentation.π S, inferInstance, fun _ ↦ trivial,
      exists_sum_map_δ_eq _⟩) trivial n

end Banach

end TauCeti
