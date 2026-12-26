/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.NormalForm.LevelSet
import TauCeti.Geometry.Manifold.NormalForm.Theorem

/-!
# Checks of the local regular value theorem on Banach manifolds

* **Spheres.** On a real Hilbert space `V`, the sphere through `x ≠ 0` centred at `0` is a level
  set of `y ↦ ‖y‖²`. The derivative of this function at `x` is `v ↦ 2 ⟪x, v⟫`, so the local regular
  value theorem flattens the sphere near `x` onto the orthogonal complement of the line through
  `x`, by an analytic chart. The unit sphere is the case `‖x‖ = 1`.
* **A Kuranishi map with a non-linear zero set.** The map `(x, y) ↦ x² − y²` on `ℝ × ℝ` has
  derivative `0` at `0`. In the identity charts it is its own normal form at `0`, with linear part
  `0` and singular part `(x, y) ↦ x² − y²`. The zero set of its Kuranishi map, onto which the chart
  carries the level set through `0`, is the union of the two diagonals, which is not a linear
  subspace.
* **The index of a finite-dimensional reduction.** The map `v ↦ v₀²` on `ℝ³`, the square of the
  first coordinate, has derivative `0` at `0`. Its Fredholm reduction at `0` has the whole of `ℝ³`
  as kernel and a line as cokernel, so the index is `3 − 1 = 2`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (3.2), Remark 3.4 and Theorem 3.5.
-/

public section

open Metric Module Set
open scoped Manifold InnerProductSpace ContDiff

namespace TauCeti.Examples.LevelSet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {x : V}

/-- In a real Hilbert space, an analytic chart centred at `x ≠ 0` flattens the sphere through `x`
centred at `0` onto the orthogonal complement of the line through `x`. -/
theorem exists_isSliceChart_sphere_norm (hx : x ≠ 0) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ⊤, x ∈ φ.source ∧ φ x = 0 ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((ℝ ∙ x)ᗮ : Set V) (sphere 0 ‖x‖) := by
  obtain ⟨φ, hxφ, -, hφ0, -, hφ⟩ :=
    ((contDiff_norm_sq ℝ (E := V) (n := ⊤)).contMDiff.contMDiffOn).exists_isSliceChart_preimage
      isOpen_univ (mem_univ x) le_top (by
        rw [mfderiv_eq_fderiv]
        exact hasRightInverse_fderiv_norm_sq (E := V) hx)
  refine ⟨φ, hxφ, hφ0, ?_⟩
  rw [mfderiv_eq_fderiv, preimage_norm_sq_singleton] at hφ
  -- `mfderiv_eq_fderiv` only inserts the identification of the tangent spaces with `V` and `ℝ`.
  exact ker_fderiv_norm_sq x ▸ hφ

/-- In a real Hilbert space, an analytic chart centred at a point `x` of the unit sphere flattens
the unit sphere onto the orthogonal complement of the line through `x`. -/
theorem exists_isSliceChart_unitSphere (hx : x ∈ sphere (0 : V) 1) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ⊤, x ∈ φ.source ∧ φ x = 0 ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((ℝ ∙ x)ᗮ : Set V) (sphere 0 1) := by
  have h := exists_isSliceChart_sphere_norm (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  rwa [mem_sphere_zero_iff_norm.1 hx] at h

/-! ### A Kuranishi map whose zero set is not a linear subspace -/

/-- The derivative of `(x, y) ↦ x² − y²` at `0` is `0`. -/
theorem hasFDerivAt_sq_sub_sq_zero :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  refine ((h₁.pow 2).sub (h₂.pow 2)).congr_fderiv ?_
  simp

/-- In the identity charts, `(x, y) ↦ x² − y²` is its own normal form at `0`, with linear part
`0` and singular part `(x, y) ↦ x² − y²`, and the zero set of its Kuranishi map is the union of the
two diagonals. -/
theorem exists_normalFormAt_sq_sub_sq :
    ∃ h : NormalFormAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ω (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) 0,
      ⇑h.domChart = id ∧ ⇑h.codChart = id ∧ h.normalForm.linear = 0 ∧
        h.normalForm.singular = (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) ∧
        {v | v ∈ h.normalForm.linear.ker ∧ h.normalForm.singular v = 0} =
          {v | v.1 = v.2 ∨ v.1 = -v.2} := by
  have hker : (0 : ℝ × ℝ →L[ℝ] ℝ).ker.IsTopCompl ⊥ := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
    exact Submodule.isTopCompl_top_bot
  have hrange : (⊤ : Submodule ℝ ℝ).IsTopCompl (0 : ℝ × ℝ →L[ℝ] ℝ).range := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    exact Submodule.isTopCompl_top_bot
  let A : AbstractNormalForm ℝ (ℝ × ℝ) ℝ ω :=
    { linear := 0
      coimage := ⊥
      cokernel := ⊤
      isTopCompl_ker_coimage := hker
      isTopCompl_cokernel_range := hrange
      source := univ
      isOpen_source := isOpen_univ
      zero_mem_source := mem_univ 0
      singular := fun p ↦ p.1 ^ 2 - p.2 ^ 2
      singular_mem_cokernel_of_mem_source := fun _ _ ↦ Submodule.mem_top
      singular_eq_zero_of_mem_source_of_mem_coimage := fun p _ hp ↦ by
        rw [Submodule.mem_bot] at hp
        simp [hp]
      singular_eq_zero_of_notMem_source := fun p hp ↦ (hp (mem_univ p)).elim
      contDiffOn_singular := ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn
      hasFDerivAt_singular_zero := hasFDerivAt_sq_sub_sq_zero }
  let e : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ω :=
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toPartialDiffeomorph
  let e' : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ω :=
    (ContinuousLinearEquiv.refl ℝ ℝ).toPartialDiffeomorph
  refine ⟨
    { domChart := e
      codChart := e'
      mem_domChart_source := ?_
      domChart_self := ?_
      codChart_self := ?_
      mapsTo := ?_
      normalForm := A
      target_subset_source := ?_
      eqOn := ?_ }, ?_, ?_, rfl, rfl, ?_⟩
  · simp [e]
  · simp [e]
  · simp [e']
  · simp [e, e']
  · simp [e, A]
  · intro v _
    simp [e, e', A, AbstractNormalForm.apply_def]
  · funext v
    simp [e]
  · funext v
    simp [e']
  · ext v
    simp [A, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The union of the two diagonals of `ℝ × ℝ` is not a linear subspace. -/
theorem not_exists_submodule_eq_diagonals :
    ¬ ∃ p : Submodule ℝ (ℝ × ℝ), (p : Set (ℝ × ℝ)) = {v | v.1 = v.2 ∨ v.1 = -v.2} := by
  rintro ⟨p, hp⟩
  have h₁ : ((1, 1) : ℝ × ℝ) ∈ p := by
    rw [← SetLike.mem_coe, hp]
    exact Or.inl rfl
  have h₂ : ((1, -1) : ℝ × ℝ) ∈ p := by
    rw [← SetLike.mem_coe, hp]
    exact Or.inr (neg_neg 1).symm
  have h := p.add_mem h₁ h₂
  rw [← SetLike.mem_coe, hp] at h
  norm_num at h

/-! ### The index of a finite-dimensional reduction -/

/-- The square `v ↦ v₀²` of the first coordinate on `ℝ³` has analytic normal-form charts at `0`
with linear part `0`, whose kernel is `ℝ³` and whose cokernel is a line: the index of its
derivative at `0` is `3 − 1 = 2`. -/
theorem exists_normalFormAt_sq_apply_zero :
    ∃ h : NormalFormAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ω (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) 0,
      h.normalForm.linear = 0 ∧ finrank ℝ h.normalForm.linear.ker = 3 ∧
        finrank ℝ h.normalForm.cokernel = 1 ∧
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) 0).toLinearMap.index =
          2 := by
  have hd : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) 0 = 0 := by
    have h₀ : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0) (ContinuousLinearMap.proj (R := ℝ) 0)
      (0 : Fin 3 → ℝ) := hasFDerivAt_apply 0 0
    have h₁ : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
      (h₀.pow 2).congr_fderiv (by simp)
    exact h₁.hasMFDerivAt.mfderiv
  have hc : ContDiff ℝ ω (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 2
  obtain ⟨h, -, -, hlin, -, -, hindex⟩ :=
    hc.contMDiff.contMDiffOn.exists_normalFormAt_of_isFredholm isOpen_univ (mem_univ 0) le_top
      (ContinuousLinearMap.isFredholm_of_finiteDimensional _)
  have hlin : h.normalForm.linear = (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) := hlin.trans hd
  have hker : finrank ℝ h.normalForm.linear.ker = 3 := by
    rw [hlin, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_fin_fun]
  have hcoker : finrank ℝ h.normalForm.cokernel = 1 := by
    have hcompl := h.normalForm.isTopCompl_cokernel_range.isCompl
    rw [hlin, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero] at hcompl
    rw [eq_top_of_isCompl_bot hcompl, finrank_top, Module.finrank_self]
  refine ⟨h, hlin, hker, hcoker, ?_⟩
  rw [← hindex, hker, hcoker]
  norm_num

end TauCeti.Examples.LevelSet
