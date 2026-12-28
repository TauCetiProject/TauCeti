/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Analysis.Calculus.NormalForm.Abstract
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.NormalForm.Index
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.NormalForm.LevelSet

/-!
# Checks of level sets in normal-form charts

* **Spheres.** On a real Hilbert space `V`, the sphere through `x ≠ 0` centred at `0` is a level
  set of `y ↦ ‖y‖²`. The derivative of this function at `x` is `v ↦ 2 ⟪x, v⟫`, so the local regular
  value theorem flattens the sphere near `x` onto the orthogonal complement of the line through
  `x`, by an analytic chart. The unit sphere is the case `‖x‖ = 1`.
* **A difference of two squares.** `(x, y) ↦ x² - y²` on `ℝ²` is an abstract normal form with
  linear part `0`, its own derivative at `0`. The zero set of its Kuranishi map, the points of the
  kernel at which the singular part vanishes, is the union of the two diagonals, which is not a
  linear subspace. So the model of a level set in the Kuranishi description can be singular.
* **An index count.** At `0`, the derivative of `v ↦ v₀²` on `ℝ³` is `0`, of index `3 - 1 = 2`. It
  is Fredholm, so the finite-dimensional reduction gives normal-form charts with linear part `0`,
  kernel `ℝ³` and a one-dimensional cokernel.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (3.2) and Theorem 3.5.
-/

public section

open Metric Set
open scoped Manifold InnerProductSpace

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

/-! ### A difference of two squares -/

variable {n : WithTop ℕ∞}

variable (n) in
/-- `(x, y) ↦ x² - y²` on `ℝ²` as an abstract normal form with linear part `0`, coimage `⊥`,
cokernel `⊤` and singular part `(x, y) ↦ x² - y²`. -/
noncomputable def diffSq : AbstractNormalForm ℝ (ℝ × ℝ) ℝ n where
  linear := 0
  coimage := ⊥
  cokernel := ⊤
  isTopCompl_ker_coimage := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
    exact Submodule.isTopCompl_top_bot
  isTopCompl_cokernel_range := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    exact Submodule.isTopCompl_top_bot
  source := univ
  isOpen_source := isOpen_univ
  zero_mem_source := mem_univ 0
  singular v := v.1 ^ 2 - v.2 ^ 2
  singular_mem_cokernel_of_mem_source _ _ := Submodule.mem_top
  singular_eq_zero_of_mem_source_of_mem_coimage v _ hv := by
    rw [(Submodule.mem_bot ℝ).1 hv, Prod.fst_zero, Prod.snd_zero, sub_self]
  singular_eq_zero_of_notMem_source v hv := absurd (mem_univ v) hv
  contDiffOn_singular := ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn
  hasFDerivAt_singular_zero := by
    refine ((hasFDerivAt_fst.pow 2).sub (hasFDerivAt_snd.pow 2)).congr_fderiv ?_
    simp

/-- The zero set of the Kuranishi map of `(x, y) ↦ x² - y²`, the points of the kernel of the linear
part where the singular part vanishes, is the union of the two diagonals. -/
theorem setOf_mem_ker_and_singular_diffSq_eq_zero :
    {v | v ∈ (diffSq n).linear.ker ∧ (diffSq n).singular v = 0} =
      {v : ℝ × ℝ | v.1 = v.2} ∪ {v | v.1 = -v.2} := by
  ext v
  simp [diffSq, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The union of the two diagonals of `ℝ²` is not a linear subspace. -/
theorem not_exists_submodule_coe_eq_union_diagonals :
    ¬ ∃ p : Submodule ℝ (ℝ × ℝ), (p : Set (ℝ × ℝ)) = {v | v.1 = v.2} ∪ {v | v.1 = -v.2} := by
  rintro ⟨p, hp⟩
  have h₁ : ((1 : ℝ), (1 : ℝ)) ∈ p := by
    rw [← SetLike.mem_coe, hp]
    exact Or.inl rfl
  have h₂ : ((1 : ℝ), (-1 : ℝ)) ∈ p := by
    rw [← SetLike.mem_coe, hp]
    exact Or.inr (neg_neg 1).symm
  have h := p.add_mem h₁ h₂
  rw [← SetLike.mem_coe, hp] at h
  norm_num at h

/-! ### An index count -/

/-- At `0`, the derivative of `v ↦ v₀²` on `ℝ³`, like every continuous linear map `ℝ³ → ℝ`, has
index `3 - 1 = 2`. -/
theorem index_fderiv_sq_apply_zero :
    (fderiv ℝ (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) 0).index = 2 := by
  rw [ContinuousLinearMap.index_eq_of_finiteDimensional, Module.finrank_fin_fun,
    Module.finrank_self]
  norm_num

/-- At `0`, the finite-dimensional reduction gives analytic normal-form charts of `v ↦ v₀²` on
`ℝ³` with linear part `0`, kernel of dimension `3` and cokernel of dimension `1`. -/
theorem exists_normalFormAt_sq_apply_zero :
    ∃ h : NormalFormAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ⊤ (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) 0,
      h.normalForm.linear = 0 ∧ Module.finrank ℝ h.normalForm.linear.ker = 3 ∧
        Module.finrank ℝ h.normalForm.cokernel = 1 := by
  have hd : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (0 : Fin 3 → ℝ)).pow 2
  obtain ⟨h, -, -, hlin, -⟩ :=
    ((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 3)).pow 2).contMDiff.contMDiffOn
      |>.exists_normalFormAt_of_isFredholm isOpen_univ (mem_univ 0) le_top
        (ContinuousLinearMap.isFredholm_of_finiteDimensional _)
  -- The two sides of `hd.hasMFDerivAt.mfderiv` are maps between the tangent spaces, which are the
  -- model spaces `ℝ³` and `ℝ` by definition.
  have hlin0 : h.normalForm.linear = 0 := hlin.trans hd.hasMFDerivAt.mfderiv
  have hker : Module.finrank ℝ h.normalForm.linear.ker = 3 := by
    rw [hlin0, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_fin_fun]
  -- The cokernel has dimension `3 - 2 = 1`, since the index of the linear part `0` is `2`.
  have hindex := h.normalForm.index_linear_eq_finrank_sub
  rw [hker, hlin0, ContinuousLinearMap.index_zero, Module.finrank_fin_fun,
    Module.finrank_self] at hindex
  exact ⟨h, hlin0, hker, by omega⟩

end TauCeti.Examples.LevelSet
