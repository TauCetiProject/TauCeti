/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# First-jet interpolation on Stein manifolds

Global holomorphic maps on a finite-dimensional Stein manifold can realize arbitrary values and
complex differentials at finitely many distinct points. This gives the independent variations of
values and differentials used in holomorphic transversality arguments.

The construction uses a global holomorphic map with injective differential at the chosen point
to realize a single jet. Squares of products of holomorphic separators make each interpolant
vanish to first order at all the other points.
-/

public section

open Function
open scoped Manifold BigOperators

namespace TauCeti.IsSteinManifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [IsSteinManifold I M]

/-- A prescribed value and differential at one point of a finite-dimensional Stein manifold
are realized by a global holomorphic map to a complex normed space. -/
theorem exists_mdifferentiable_mvfderiv_eq [FiniteDimensional ℂ E]
    (x : M) (v : F) (D : TangentSpace I x →L[ℂ] F) :
    ∃ f : M → F, MDifferentiable I 𝓘(ℂ, F) f ∧ f x = v ∧ mvfderiv I f x = D := by
  obtain ⟨g, hg, hinj⟩ := exists_mdifferentiable_injective_mfderiv (I := I) x
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (injective_mvfderiv_iff.mpr hinj)
  let A : E →L[ℂ] F := D.comp L
  let b : F := v - A (g x)
  have hAg := A.differentiable.comp_mdifferentiable hg
  refine ⟨fun y ↦ b + (A ∘ g) y, mdifferentiable_const.add hAg, ?_, ?_⟩
  · simp [b]
  rw [mvfderiv_const_add, A.mvfderiv_comp (hg x)]
  ext w
  simp only [A, ContinuousLinearMap.comp_apply, hL w]

/-- A global scalar holomorphic function can be normalized to take value one at one point
and zero on a finite set of other points. -/
theorem exists_mdifferentiable_eq_one_eq_zero {x : M} {s : Finset M} (hx : x ∉ s) :
    ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
  classical
  have hsep (y : s) : ∃ g : M → ℂ, MDifferentiable I 𝓘(ℂ) g ∧ g x = 1 ∧ g y = 0 := by
    obtain ⟨g, hg, hne⟩ := exists_mdifferentiable_apply_ne (I := I)
      (fun h : x = y ↦ hx (h ▸ y.property))
    let a := (g x - g y)⁻¹
    refine ⟨a • (g - fun _ ↦ g y), (hg.sub mdifferentiable_const).const_smul a, ?_, ?_⟩
    · simp [a, sub_ne_zero.mpr hne]
    · simp
  choose g hg hgx hgy using hsep
  refine ⟨∏ y, g y, .prod (fun y _ ↦ hg y), ?_, ?_⟩
  · simp [hgx]
  · intro y hy
    rw [Fintype.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨y, hy⟩) (hgy ⟨y, hy⟩)

/-- **Finite first-jet interpolation.** On a finite-dimensional Stein manifold, any values and
complex differentials prescribed at finitely many distinct points are realized simultaneously
by a single global holomorphic map to a complex normed space. -/
theorem exists_mdifferentiable_forall_mvfderiv_eq [FiniteDimensional ℂ E]
    {ι : Type*} [Finite ι] {x : ι → M} (hx : Injective x) (v : ι → F)
    (D : ∀ i, TangentSpace I (x i) →L[ℂ] F) :
    ∃ f : M → F, MDifferentiable I 𝓘(ℂ, F) f ∧
      ∀ i, f (x i) = v i ∧ mvfderiv I f (x i) = D i := by
  classical
  let := Fintype.ofFinite ι
  have hsep (i : ι) : ∃ g : M → ℂ, MDifferentiable I 𝓘(ℂ) g ∧
      g (x i) = 1 ∧ ∀ j ≠ i, g (x j) = 0 := by
    let s := (Finset.univ.erase i).image x
    have hi : x i ∉ s := by simp [s, hx.eq_iff]
    obtain ⟨g, hg, hgi, hg0⟩ := exists_mdifferentiable_eq_one_eq_zero (I := I) hi
    exact ⟨g, hg, hgi, fun j hj ↦ hg0 (x j) (Finset.mem_image_of_mem x (by simp [hj]))⟩
  choose g hg hg1 hg0 using hsep
  let q (i : ι) := g i * g i
  have hq (i : ι) : MDifferentiable I 𝓘(ℂ) (q i) := (hg i).mul (hg i)
  have hq1 (i : ι) : q i (x i) = 1 := by simp [q, hg1]
  have hq0 {i j : ι} (h : j ≠ i) : q i (x j) = 0 := by simp [q, hg0 i j h]
  have hqd {i j : ι} (h : j ≠ i) : mvfderiv I (q i) (x j) = 0 := by
    simp [q, mvfderiv_mul (hg i _) (hg i _), hg0 i j h]
  -- The correction at the selected point cancels the derivative of its scalar factor.
  choose f hf hfval hfder using fun i ↦ exists_mdifferentiable_mvfderiv_eq
    (I := I) (x i) (v i) (D i - (mvfderiv I (q i) (x i)).smulRight (v i))
  let p (i : ι) := q i • f i
  have hp (i : ι) : MDifferentiable I 𝓘(ℂ, F) (p i) := (hq i).smul (hf i)
  have hsum : MDifferentiable I 𝓘(ℂ, F) (∑ i, p i) := .sum (fun i _ ↦ hp i)
  refine ⟨∑ i, p i, hsum, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_single j ?_ (by simp) |>.trans ?_
    · intro i _ hi
      simp [p, hq0 hi.symm]
    · simp [p, hq1, hfval]
  · have hjet (i : ι) : mvfderiv I (p i) (x j) = if i = j then D j else 0 := by
      dsimp only [p]
      rw [mvfderiv_smul (hq i _) (hf i _)]
      by_cases hij : i = j
      · subst i
        simp [hq1, hfval, hfder]
      · simp [hij, hq0 (Ne.symm hij), hqd (Ne.symm hij)]
    rw [Finset.sum_fn, mvfderiv_fun_sum (fun i _ ↦ hp i (x j))]
    simp [hjet]

end TauCeti.IsSteinManifold
