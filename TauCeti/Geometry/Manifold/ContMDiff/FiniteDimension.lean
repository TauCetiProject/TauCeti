/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Smooth finite-dimensional families of continuous linear maps

A family of continuous linear maps with finite-dimensional domain is smooth exactly when all
its evaluations are smooth. The source may be a manifold with corners. These criteria recover
joint Christoffel regularity from smooth contractions. The general forms allow the maps to be
linear over a larger field `𝕜'` than the manifold's field `𝕜`, for example complex-linear maps
parametrized by a real manifold.

For a map into a finite-dimensional normed space, the corresponding scalar criterion says that
it is smooth exactly when its composites with continuous linear functionals are smooth. It is
stated within a set, at a point and on the whole manifold
(`TauCeti.contMDiffWithinAt_iff_forall_continuousLinearMap_comp`,
`TauCeti.contMDiffAt_iff_forall_continuousLinearMap_comp` and
`TauCeti.contMDiff_iff_forall_continuousLinearMap_comp`).

It suffices to test a set of functionals that separates points, if the values of the map span a
finite-dimensional space. For example, let `g y` be functions that depend on a parameter `y` and
span a finite-dimensional space. If the value of `g y` at every point is smooth in `y` at `y = x`,
then so is `ℓ (g y)` for every linear functional `ℓ`
(`TauCeti.contMDiffAt_dual_apply_of_forall_mem`).

## Formal sources

The finite-dimensional identification follows Mathlib's `contDiffWithinAt_clm_apply`, by
Sébastien Gouëzel and Floris van Doorn; the proof uses the same continuous linear equivalence.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 G H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {f : M → E →L[𝕜] F} {s : Set M} {x : M}

omit [CompleteSpace 𝕜] in
/-- A family of `𝕜'`-linear maps on a finite-dimensional `𝕜'`-space, parametrized by a manifold
over a subfield `𝕜`, is smooth within a set exactly when its applications to every fixed vector
are smooth within that set. -/
theorem contMDiffWithinAt_clm_apply_of_isScalarTower {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [CompleteSpace 𝕜'] {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [FiniteDimensional 𝕜' E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']
    {f : M → E' →L[𝕜'] F'} :
    ContMDiffWithinAt I 𝓘(𝕜, E' →L[𝕜'] F') n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(𝕜, F') n (fun y ↦ f y v) s x := by
  refine ⟨fun h v ↦ ((ContinuousLinearMap.apply 𝕜' F' v).restrictScalars 𝕜).contMDiff
    |>.contMDiffAt.comp_contMDiffWithinAt x h, fun h ↦ ?_⟩
  let d := finrank 𝕜' E'
  have hd : d = finrank 𝕜' (Fin d → 𝕜') := (finrank_fin_fun 𝕜').symm
  let e := ((ContinuousLinearEquiv.ofFinrankEq hd).arrowCongr (1 : F' ≃L[𝕜'] F')).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have he : ContMDiffWithinAt I 𝓘(𝕜, Fin d → F') n (fun y ↦ e (f y)) s x :=
    contMDiffWithinAt_pi_module_iff.mpr fun i ↦ h _
  exact ((e.symm.restrictScalars' 𝕜).contDiff.contDiffAt.comp_contMDiffWithinAt he).congr
    (fun y _ ↦ by simp) (by simp)

omit [CompleteSpace 𝕜] in
/-- A family of `𝕜'`-linear maps on a finite-dimensional `𝕜'`-space, parametrized by a manifold
over a subfield `𝕜`, is smooth at a point exactly when its applications to every fixed vector
are smooth there. -/
theorem contMDiffAt_clm_apply_of_isScalarTower {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [CompleteSpace 𝕜'] {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [FiniteDimensional 𝕜' E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']
    {f : M → E' →L[𝕜'] F'} :
    ContMDiffAt I 𝓘(𝕜, E' →L[𝕜'] F') n f x ↔
      ∀ v, ContMDiffAt I 𝓘(𝕜, F') n (fun y ↦ f y v) x :=
  contMDiffWithinAt_clm_apply_of_isScalarTower

/-- A family of continuous linear maps on a finite-dimensional space is smooth within a set
exactly when its applications to every fixed vector are smooth within that set. -/
theorem contMDiffWithinAt_clm_apply :
    ContMDiffWithinAt I 𝓘(𝕜, E →L[𝕜] F) n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(𝕜, F) n (fun y ↦ f y v) s x :=
  contMDiffWithinAt_clm_apply_of_isScalarTower

/-- A family of continuous linear maps on a finite-dimensional space is smooth at a manifold
point exactly when its applications to every fixed vector are smooth there. -/
theorem contMDiffAt_clm_apply :
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n f x ↔
      ∀ v, ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ f y v) x :=
  contMDiffWithinAt_clm_apply

/-- A map into a finite-dimensional normed space is smooth within a set at a point exactly when all
of its composites with continuous linear functionals are smooth within that set there. -/
theorem contMDiffWithinAt_iff_forall_continuousLinearMap_comp {g : M → E} :
    ContMDiffWithinAt I 𝓘(𝕜, E) n g s x ↔
      ∀ ℓ : E →L[𝕜] 𝕜, ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ ℓ (g y)) s x := by
  refine ⟨fun h ℓ ↦ ℓ.contMDiffAt.comp_contMDiffWithinAt x h, fun h ↦ ?_⟩
  let e := (Module.finBasis 𝕜 E).equivFunL
  have he : ContMDiffWithinAt I 𝓘(𝕜, Fin (finrank 𝕜 E) → 𝕜) n (fun y ↦ e (g y)) s x :=
    contMDiffWithinAt_pi_module_iff.2 fun i ↦
      h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have hg : ContMDiffWithinAt I 𝓘(𝕜, E) n (fun y ↦ e.symm (e (g y))) s x :=
    e.symm.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt x he
  simpa only [e.symm_apply_apply] using hg

/-- A map into a finite-dimensional normed space is smooth at a point exactly when all of its
composites with continuous linear functionals are smooth there. -/
theorem contMDiffAt_iff_forall_continuousLinearMap_comp {g : M → E} :
    ContMDiffAt I 𝓘(𝕜, E) n g x ↔
      ∀ ℓ : E →L[𝕜] 𝕜, ContMDiffAt I 𝓘(𝕜) n (fun y ↦ ℓ (g y)) x :=
  contMDiffWithinAt_iff_forall_continuousLinearMap_comp

/-- A map into a finite-dimensional normed space is smooth exactly when all of its
composites with continuous linear functionals are smooth. -/
theorem contMDiff_iff_forall_continuousLinearMap_comp {g : M → E} :
    ContMDiff I 𝓘(𝕜, E) n g ↔
      ∀ ℓ : E →L[𝕜] 𝕜, ContMDiff I 𝓘(𝕜) n (fun y ↦ ℓ (g y)) :=
  ⟨fun h ℓ ↦ ℓ.contMDiff.comp h,
    fun h x ↦ contMDiffAt_iff_forall_continuousLinearMap_comp.2 fun ℓ ↦ h ℓ x⟩

section Dual

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {V : Type*} [AddCommGroup V] [Module 𝕜' V] {S : Set (Dual 𝕜' V)} {g : M → V}

variable [FiniteDimensional 𝕜' (Submodule.span 𝕜' (Set.range g))]

omit [CompleteSpace 𝕜] in
/-- Let `S` be a set of linear functionals that separates the points of a vector space `V`, and let
the values of `g : M → V` span a finite-dimensional space. If the composites of `g` with the
functionals in `S` are smooth within a set at a point, then so are its composites with all linear
functionals. The scalars of `V` may be a larger field than that of the manifold. -/
theorem contMDiffWithinAt_dual_apply_of_forall_mem (hS : ∀ v ≠ 0, ∃ ℓ ∈ S, ℓ v ≠ 0)
    (hg : ∀ ℓ ∈ S, ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) s x) (ℓ : Dual 𝕜' V) :
    ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) s x := by
  obtain ⟨ℓ', hℓ', h⟩ :=
    ℓ.exists_mem_span_eqOn (Submodule.span 𝕜' (Set.range g)) fun v _ hv ↦ hS v hv
  rw [← funext fun y ↦ h (Submodule.subset_span ⟨y, rfl⟩)]
  clear h
  induction hℓ' using Submodule.span_induction with
  | mem ℓ hℓ => exact hg ℓ hℓ
  | zero => exact contMDiffWithinAt_const
  | add ℓ ℓ' _ _ h h' => exact h.add h'
  | smul c ℓ _ h =>
    exact (ContinuousLinearMap.mul 𝕜 𝕜' c).contMDiffAt.comp_contMDiffWithinAt x h

omit [CompleteSpace 𝕜] in
/-- The form of `contMDiffWithinAt_dual_apply_of_forall_mem` for smoothness at a point. -/
theorem contMDiffAt_dual_apply_of_forall_mem (hS : ∀ v ≠ 0, ∃ ℓ ∈ S, ℓ v ≠ 0)
    (hg : ∀ ℓ ∈ S, ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) x) (ℓ : Dual 𝕜' V) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) x :=
  contMDiffWithinAt_dual_apply_of_forall_mem hS hg ℓ

omit [CompleteSpace 𝕜] in
/-- In the situation of `contMDiffWithinAt_dual_apply_of_forall_mem`, the functional may also depend
on the parameter, as long as its value at every fixed vector is smooth. -/
theorem contMDiffWithinAt_dual_apply_apply_of_forall_mem (hS : ∀ v ≠ 0, ∃ ℓ ∈ S, ℓ v ≠ 0)
    (hg : ∀ ℓ ∈ S, ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) s x) {L : M → Dual 𝕜' V}
    (hL : ∀ v, ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ L y v) s x) :
    ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ L y (g y)) s x := by
  let b := finBasis 𝕜' (Submodule.span 𝕜' (Set.range g))
  choose c hc using fun j ↦ (b.coord j).exists_extend
  have h (y : M) : g y = ∑ j, c j (g y) • (b j : V) := by
    have hy := congrArg Subtype.val (b.sum_repr ⟨g y, Submodule.subset_span ⟨y, rfl⟩⟩)
    rw [Submodule.coe_sum] at hy
    refine hy.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Submodule.coe_smul, ← b.coord_apply, ← hc j, LinearMap.comp_apply, Submodule.subtype_apply]
  have h' (y : M) : L y (g y) = ∑ j, c j (g y) * L y (b j) := by
    conv_lhs => rw [h y]
    simp
  simp only [h']
  exact contMDiffWithinAt_finsetSum fun j _ ↦
    contDiff_mul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
      ((contMDiffWithinAt_dual_apply_of_forall_mem hS hg (c j)).prodMk_space (hL _))

omit [CompleteSpace 𝕜] in
/-- The form of `contMDiffWithinAt_dual_apply_apply_of_forall_mem` for smoothness at a point. -/
theorem contMDiffAt_dual_apply_apply_of_forall_mem (hS : ∀ v ≠ 0, ∃ ℓ ∈ S, ℓ v ≠ 0)
    (hg : ∀ ℓ ∈ S, ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ ℓ (g y)) x) {L : M → Dual 𝕜' V}
    (hL : ∀ v, ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ L y v) x) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ L y (g y)) x :=
  contMDiffWithinAt_dual_apply_apply_of_forall_mem hS hg hL

end Dual

end TauCeti

end
