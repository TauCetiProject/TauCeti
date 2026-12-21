/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree

/-!
# The harmonic projection and the Green operator of functions

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of positive
dimension `m = k + 1`. The harmonic projection and the Green operator of
`TauCeti.Geometry.Manifold.DeRham.Harmonic.Green` and
`TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree` are built in the positive degrees. This file
builds them on smooth functions, where the Hodge Laplacian is `Δ = d*d`.

**The harmonic projection.** By the Hodge decomposition of functions
(`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`), the harmonic functions, which are the
locally constant ones, and the coexact functions `d*β` are complementary subspaces
(`TauCeti.isCompl_harmonicForms_coexactForms_zero`). The **harmonic projection**
`H : C^∞(M) → ℋ⁰(M)` (`TauCeti.harmonicProjectionZero`) is the projection onto the harmonic
functions along the coexact ones, so `H f` is the unique harmonic function with `f - H f` coexact
(`TauCeti.harmonicProjectionZero_eq_iff`), and `H` vanishes exactly on the coexact functions
(`TauCeti.ker_harmonicProjectionZero`). A coexact function is orthogonal to the closed, in
particular to the harmonic, functions, so `H` is the orthogonal projection onto the harmonic
functions for the pairing `∫_M ⟨f, g⟩ vol`
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`).

**The Poisson equation.** A coexact function `d*β` is `Δg = d*dg` for a smooth function `g`
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`). The Hodge star turns this into the
Poisson equation for top forms: `⋆d*β = -d⋆β` is an exact top form, so it is `Δγ` for a top form
`γ` (`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`), and since `⋆` commutes with `Δ`
(`TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`), `d*β = ⋆⋆d*β = Δ(⋆γ)`.

**The Green operator.** Hence `Δ` restricts to a linear automorphism of the coexact functions,
and the **Green operator** `G` (`TauCeti.greenOperatorZero`) is its inverse applied to `f - H f`:
`G f` is the unique smooth function with `H (G f) = 0` and `Δ (G f) = f - H f`
(`TauCeti.greenOperatorZero_eq_iff`). So the exact one-form `d (G f)` solves the divergence equation
`d* (d (G f)) = f - H f` (`TauCeti.codifferential_mextDerivₗ_greenOperatorZero`). The Green
operator intertwines the exterior derivative and the codifferential with the Green operator of
one-forms: `G (df) = d (G f)` and `G (d*β) = d* (G β)`
(`TauCeti.greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
`TauCeti.greenOperatorZero_codifferential` in dimension at least two, and their top-degree forms
`TauCeti.greenOperatorTop_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
`TauCeti.greenOperatorZero_codifferential_eq_codifferential_greenOperatorTop` when `m = 1`).

**On sections.** Read on the smooth sections of the bundle `Λ⁰ T*M`, as the Hodge Laplacian
`TauCeti.hodgeLaplacianSection` is, the Green operator is `TauCeti.greenOperatorZeroSection`.
There `G` commutes with `Δ`, and `Δ G Δ = Δ` and `G Δ G = G`, so `G` is the group inverse `Δ^#` of
`Δ` (`TauCeti.groupInverse_hodgeLaplacianSection_zero`). In this form its complexification is a
classical pseudodifferential operator of order `-2`
(`complexifyLinearMap_greenOperatorZeroSection_mem_sectionClassicalPseudodifferentialOperators`
in the namespace `TauCeti`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Ends`).

**The Hodge star.** The Hodge star `⋆ : Ω⁰(M) → Ωᵐ(M)` commutes with `Δ`, so it carries the
harmonic projection and the Green operator of functions to those of top forms:
`⋆ (H f) = H (⋆f)` and `⋆ (G f) = G (⋆f)` (`TauCeti.hodgeStar_harmonicProjectionZero`,
`TauCeti.hodgeStar_greenOperatorZero`). In particular `H` preserves integrals,
`∫_M H f vol = ∫_M f vol` (`TauCeti.integralTopForm_hodgeStar_harmonicProjectionZero`).

**The `L²` classes.** The `L²` realization of `Δ = d*d` on functions is `(d_w)† d_w`, for the weak
exterior derivative `d_w` (`TauCeti.L2Form.weakExtDeriv`), and its kernel consists of the weakly
closed functions (`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). A smooth function is weakly
closed exactly when it is harmonic
(`TauCeti.toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms`), and coexact functions are
orthogonal to the weakly closed ones. So the `L²` class of `H f` is the orthogonal projection of the
class of `f` onto the weakly closed functions (`TauCeti.toL2Form_harmonicProjectionZero`), and the
class of `G f` is orthogonal to them and is sent by `(d_w)† d_w` to the class of `f - H f`
(`TauCeti.toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv`,
`TauCeti.toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv`).

## Main definitions

* `TauCeti.harmonicProjectionZero`: the harmonic projection of smooth functions.
* `TauCeti.greenOperatorZero`: the Green operator of the Hodge Laplacian on smooth functions.
* `TauCeti.greenOperatorZeroSection`: the same operator on the smooth sections of `Λ⁰ T*M`.

## Main results

* `TauCeti.harmonicProjectionZero_eq_iff`, `TauCeti.sub_harmonicProjectionZero_mem_coexactForms`:
  `H f` is the harmonic function with `f - H f` coexact.
* `TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`: `f - H f` is orthogonal to
  the harmonic functions.
* `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`: the Poisson equation `Δg = f` is
  solvable exactly when `f` is coexact.
* `TauCeti.hodgeLaplacian_greenOperatorZero`, `TauCeti.harmonicProjectionZero_greenOperatorZero`,
  `TauCeti.greenOperatorZero_eq_iff`: `Δ (G f) = f - H f` and `H (G f) = 0`, which characterize
  `G f`.
* `TauCeti.greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
  `TauCeti.greenOperatorZero_codifferential`: `G (df) = d (G f)` and `G (d*β) = d* (G β)`.
* `TauCeti.groupInverse_hodgeLaplacianSection_zero`: on sections, `G` is the group inverse of `Δ`.
* `TauCeti.hodgeStar_harmonicProjectionZero`, `TauCeti.hodgeStar_greenOperatorZero`: the Hodge
  star intertwines the objects of degree zero with those of the top degree.
* `TauCeti.toL2Form_harmonicProjectionZero`: the `L²` class of `H f` is the orthogonal projection
  of the class of `f` onto the weakly closed functions.
* `TauCeti.toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv`,
  `TauCeti.toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv`: the `L²` class of `G f`
  is the `L²` solution of `Δ w = f - H f` orthogonal to the harmonic functions.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8–6.10 (the Hodge decomposition and the Green operator).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hl : 0 + (k + 1) = m)

/-! ### The harmonic projection -/

/-- **The harmonic projection** of smooth functions on a compact oriented Riemannian manifold of
positive dimension without boundary: the projection onto the harmonic functions along the coexact
functions. -/
def harmonicProjectionZero : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 →ₗ[ℝ] harmonicForms o hl :=
  (harmonicForms o hl).projectionOnto _ (isCompl_harmonicForms_coexactForms_zero o hl)

/-- **A function differs from its harmonic projection by a coexact function.** -/
theorem sub_harmonicProjectionZero_mem_coexactForms
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    f - harmonicProjectionZero o hl f ∈ coexactForms o hl := by
  rw [harmonicProjectionZero, Submodule.coe_projectionOnto_apply]
  exact Submodule.sub_projection_mem _ f

/-- **The harmonic projection is the identity on harmonic functions.** -/
@[simp]
theorem harmonicProjectionZero_coe (α : harmonicForms o hl) :
    harmonicProjectionZero o hl α = α :=
  Submodule.projectionOnto_apply_left _ α

/-- **The harmonic projection fixes harmonic functions**, read as smooth functions. -/
theorem coe_harmonicProjectionZero_of_mem {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hf : f ∈ harmonicForms o hl) :
    (harmonicProjectionZero o hl f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = f :=
  congrArg Subtype.val (harmonicProjectionZero_coe o hl ⟨f, hf⟩)

/-- **Characterization of the harmonic projection**: `H f` is the harmonic function `η` such that
`f - η` is coexact. -/
theorem harmonicProjectionZero_eq_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    {η : harmonicForms o hl} :
    harmonicProjectionZero o hl f = η ↔ f - η ∈ coexactForms o hl := by
  refine ⟨fun h ↦ h ▸ sub_harmonicProjectionZero_mem_coexactForms o hl f, fun h ↦ ?_⟩
  -- `H f - η` is harmonic and, as the difference of `f - η` and `f - H f`, coexact.
  refine Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1
    (isCompl_harmonicForms_coexactForms_zero o hl).disjoint _
    (sub_mem (harmonicProjectionZero o hl f).property η.property) ?_))
  simpa using sub_mem h (sub_harmonicProjectionZero_mem_coexactForms o hl f)

/-- **The harmonic projection vanishes exactly on the coexact functions.** -/
theorem harmonicProjectionZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    harmonicProjectionZero o hl f = 0 ↔ f ∈ coexactForms o hl :=
  Submodule.projectionOnto_apply_eq_zero_iff _

/-- **Functions with the same harmonic projection** are those differing by a coexact function. -/
theorem harmonicProjectionZero_eq_harmonicProjectionZero_iff
    {f g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    harmonicProjectionZero o hl f = harmonicProjectionZero o hl g ↔ f - g ∈ coexactForms o hl := by
  rw [← sub_eq_zero, ← map_sub, harmonicProjectionZero_eq_zero_iff]

/-- The kernel of the harmonic projection is the space of coexact functions. -/
theorem ker_harmonicProjectionZero :
    LinearMap.ker (harmonicProjectionZero o hl) = coexactForms o hl :=
  Submodule.ker_projectionOnto _

/-- The harmonic projection is onto the harmonic functions. -/
theorem harmonicProjectionZero_surjective : Function.Surjective (harmonicProjectionZero o hl) :=
  Submodule.projectionOnto_surjective _

/-- The remainder `f - H f` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionZero_sub_harmonicProjectionZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (f - harmonicProjectionZero o hl f) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionZero_coe, sub_self]

/-- **Harmonic projections are harmonic**: `Δ (H f) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (harmonicProjectionZero o hl f) = 0 :=
  (mem_harmonicForms o hl _).1 (Submodule.coe_mem _)

/-- **Harmonic projections are locally constant**: `d (H f) = 0`. -/
@[simp]
theorem mextDerivₗ_harmonicProjectionZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0
      (harmonicProjectionZero o hl f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = 0 :=
  (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, CoordinateSpace n) _).1
    (harmonicForms_le_closedForms o hl (Submodule.coe_mem _))

/-- **Coexact functions have zero harmonic projection.** -/
@[simp]
theorem harmonicProjectionZero_codifferential (hl' : 0 + 1 + k = m)
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    harmonicProjectionZero o hl (SmoothForm.codifferential o hl' β) = 0 :=
  (harmonicProjectionZero_eq_zero_iff o hl).2 ((mem_coexactForms_add_one o hl _).2 ⟨β, rfl⟩)

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ g) = H (d*(dg)) = 0`. -/
@[simp]
theorem harmonicProjectionZero_hodgeLaplacian (g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (SmoothForm.hodgeLaplacian o hl g) = 0 := by
  rw [SmoothForm.hodgeLaplacian_zero_add_one o hl (by omega),
    harmonicProjectionZero_codifferential]

/-- **`f - H f` is orthogonal to the harmonic functions**: for every smooth function `f` and
harmonic function `η`, `∫_M ⟨f - H f, η⟩ vol = 0`. So the harmonic projection is the orthogonal
projection onto the harmonic functions. -/
theorem integralTopForm_inner_sub_harmonicProjectionZero_eq_zero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) (η : harmonicForms o hl) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 0
      ((f - harmonicProjectionZero o hl f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0).val x)
      ((η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0).val x) • riemannianVolumeForm o x) = 0 := by
  -- `f - H f = d*β` is orthogonal to the closed function `η`.
  obtain ⟨β, hβ⟩ :=
    (mem_coexactForms_add_one o hl _).1 (sub_harmonicProjectionZero_mem_coexactForms o hl f)
  rw [← hβ]
  refine (congrArg (integralTopForm o) (funext fun x ↦ ?_)).trans
    (SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero o
      (by omega : 0 + 1 + k = m)
      ((mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, CoordinateSpace n) _).1
        (harmonicForms_le_closedForms o hl η.property)) β
      (.inl (by simp [compactlySupportedForms_eq_top])))
  rw [alternatingFormInner_comm]

/-! ### The Poisson equation -/

/-- **Solvability of the Poisson equation for functions.** On a compact oriented Riemannian
manifold of positive dimension without boundary, a smooth function is the Hodge Laplacian
`Δg = d*dg` of a smooth function exactly when its harmonic projection vanishes, that is when it is
coexact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionZero :
    LinearMap.range (SmoothForm.hodgeLaplacian o hl) =
      LinearMap.ker (harmonicProjectionZero o hl) := by
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact harmonicProjectionZero_hodgeLaplacian o hl g
  have hk : k + 1 + 0 = m := by omega
  have hl' : 0 + 1 + k = m := by omega
  -- `c = d*β`, and `⋆c = -d⋆β` is an exact top form, so `⋆c = Δγ` for a top form `γ`.
  obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1
    ((harmonicProjectionZero_eq_zero_iff o hl).1 hc)
  have hex : SmoothForm.hodgeStar o hl (SmoothForm.codifferential o hl' β) ∈
      LinearMap.ker (harmonicProjectionTop o hk) := by
    rw [ker_harmonicProjectionTop, SmoothForm.hodgeStar_codifferential o hl' hl]
    exact Submodule.smul_mem _ _ ((exactForms_succ _ k).ge ⟨_, rfl⟩)
  obtain ⟨γ, hγ⟩ := (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk).ge hex
  -- Then `d*β = ⋆⋆d*β = ⋆Δγ = Δ⋆γ`.
  refine ⟨SmoothForm.hodgeStar o hk γ, ?_⟩
  rw [← SmoothForm.hodgeStar_hodgeLaplacian o hk hl, hγ, SmoothForm.hodgeStar_hodgeStar, zero_mul,
    pow_zero, one_smul]

/-- **The Poisson equation for functions**: for every smooth function `f` there is a smooth
function `g` with `Δg = f - H f`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjectionZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    ∃ g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      SmoothForm.hodgeLaplacian o hl g = f - harmonicProjectionZero o hl f :=
  (range_hodgeLaplacian_eq_ker_harmonicProjectionZero o hl).ge
    (harmonicProjectionZero_sub_harmonicProjectionZero o hl f)

/-- **A function with zero harmonic projection and zero Hodge Laplacian vanishes**: such a function
is harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionZero_eq_zero
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hΔ : SmoothForm.hodgeLaplacian o hl g = 0) (hH : harmonicProjectionZero o hl g = 0) :
    g = 0 := by
  rw [← coe_harmonicProjectionZero_of_mem o hl ((mem_harmonicForms o hl g).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian on smooth functions of a compact oriented
Riemannian manifold of positive dimension without boundary: `G f` is the unique smooth function
with zero harmonic projection and `Δ (G f) = f - H f` (`TauCeti.greenOperatorZero_eq_iff`). It is
the Green operator `LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
def greenOperatorZero :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 →ₗ[ℝ] SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 :=
  (SmoothForm.hodgeLaplacian o hl).greenOperator (harmonicProjectionZero o hl)
    (fun _ ↦ coe_harmonicProjectionZero_of_mem o hl)
    (Submodule.ext fun f ↦ LinearMap.mem_ker.trans (mem_harmonicForms o hl f).symm)
    (range_hodgeLaplacian_eq_ker_harmonicProjectionZero o hl)

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G f) = f - H f`. -/
@[simp]
theorem hodgeLaplacian_greenOperatorZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (greenOperatorZero o hl f) = f - harmonicProjectionZero o hl f :=
  LinearMap.apply_greenOperator _ _ _ _ _ f

/-- **The Green operator takes coexact values**: `H (G f) = 0`. -/
@[simp]
theorem harmonicProjectionZero_greenOperatorZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (greenOperatorZero o hl f) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ f

/-- **The Hodge decomposition `f = H f + Δ (G f)` of a function.** -/
theorem harmonicProjectionZero_add_hodgeLaplacian_greenOperatorZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl f + SmoothForm.hodgeLaplacian o hl (greenOperatorZero o hl f) =
      f := by
  rw [hodgeLaplacian_greenOperatorZero, add_sub_cancel]

/-- **Characterization of the Green operator**: `G f` is the unique smooth function `g` with zero
harmonic projection and `Δg = f - H f`. -/
theorem greenOperatorZero_eq_iff {f g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = g ↔
      harmonicProjectionZero o hl g = 0 ∧
        SmoothForm.hodgeLaplacian o hl g = f - harmonicProjectionZero o hl f :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the coexact functions**:
`G (Δ g) = g - H g`. -/
@[simp]
theorem greenOperatorZero_hodgeLaplacian (g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperatorZero o hl (SmoothForm.hodgeLaplacian o hl g) = g - harmonicProjectionZero o hl g :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ g

/-- **The Green operator vanishes exactly on the harmonic functions.** -/
theorem greenOperatorZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = 0 ↔ f ∈ harmonicForms o hl :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The kernel of the Green operator is the space of harmonic functions. -/
theorem ker_greenOperatorZero : LinearMap.ker (greenOperatorZero o hl) = harmonicForms o hl :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The Green operator kills harmonic functions. -/
@[simp]
theorem greenOperatorZero_coe (α : harmonicForms o hl) :
    greenOperatorZero o hl (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = 0 :=
  (greenOperatorZero_eq_zero_iff o hl).2 α.property

/-- The range of the Green operator is the kernel of the harmonic projection, the coexact
functions. -/
theorem range_greenOperatorZero :
    LinearMap.range (greenOperatorZero o hl) = LinearMap.ker (harmonicProjectionZero o hl) :=
  LinearMap.range_greenOperator _ _ _ _ _

/-- **The divergence equation**: the exact one-form `d (G f)` satisfies
`d* (d (G f)) = Δ (G f) = f - H f`. -/
@[simp]
theorem codifferential_mextDerivₗ_greenOperatorZero (hl' : 0 + 1 + k = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.codifferential o hl'
        (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f)) =
      f - harmonicProjectionZero o hl f := by
  rw [← SmoothForm.hodgeLaplacian_zero_add_one o hl hl', hodgeLaplacian_greenOperatorZero]

/-! ### The Green operator on sections -/

/-- **The Green operator on sections** of functions: the Green operator
`TauCeti.greenOperatorZero` of smooth functions, read on the smooth sections of the bundle
`Λ⁰ T*M`, as the Hodge Laplacian `TauCeti.hodgeLaplacianSection` is. -/
def greenOperatorZeroSection :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯ :=
  (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 0).conj
    (greenOperatorZero o hl)

/-- The section `G s` is the Green operator of the smooth function `s`. -/
@[simp]
theorem ofContMDiffSection_greenOperatorZeroSection
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (greenOperatorZeroSection o hl s) =
      greenOperatorZero o hl (SmoothBundleForm.ofContMDiffSection s) := by
  simp [greenOperatorZeroSection, LinearEquiv.conj_apply]

/-- **The Green operator commutes with the Hodge Laplacian** on the smooth sections of `Λ⁰ T*M`. -/
theorem commute_hodgeLaplacianSection_greenOperatorZeroSection :
    Commute (hodgeLaplacianSection o hl) (greenOperatorZeroSection o hl) :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, greenOperatorZero_hodgeLaplacian]

/-- **`Δ G Δ = Δ`** on the smooth sections of `Λ⁰ T*M`. -/
theorem hodgeLaplacianSection_comp_greenOperatorZeroSection_comp_hodgeLaplacianSection :
    hodgeLaplacianSection o hl ∘ₗ greenOperatorZeroSection o hl ∘ₗ hodgeLaplacianSection o hl =
      hodgeLaplacianSection o hl :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, hodgeLaplacian_harmonicProjectionZero]

/-- **`G Δ G = G`** on the smooth sections of `Λ⁰ T*M`. -/
theorem greenOperatorZeroSection_comp_hodgeLaplacianSection_comp_greenOperatorZeroSection :
    greenOperatorZeroSection o hl ∘ₗ hodgeLaplacianSection o hl ∘ₗ greenOperatorZeroSection o hl =
      greenOperatorZeroSection o hl :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection]

/-- The range and the kernel of the Hodge Laplacian on the smooth sections of `Λ⁰ T*M` are
complementary. -/
theorem isCompl_range_ker_hodgeLaplacianSection_zero :
    IsCompl (LinearMap.range (hodgeLaplacianSection o hl))
      (LinearMap.ker (hodgeLaplacianSection o hl)) :=
  LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorZeroSection o hl)
    (hodgeLaplacianSection_comp_greenOperatorZeroSection_comp_hodgeLaplacianSection o hl)

/-- **The Green operator is the group inverse of the Hodge Laplacian** on the smooth sections of
`Λ⁰ T*M`: it vanishes on the harmonic functions and inverts `Δ` on its range. -/
theorem groupInverse_hodgeLaplacianSection_zero
    (h : IsCompl (LinearMap.range (hodgeLaplacianSection o hl))
      (LinearMap.ker (hodgeLaplacianSection o hl))) :
    (hodgeLaplacianSection o hl).groupInverse h = greenOperatorZeroSection o hl :=
  LinearMap.groupInverse_eq_of_commute h
    (commute_hodgeLaplacianSection_greenOperatorZeroSection o hl)
    (hodgeLaplacianSection_comp_greenOperatorZeroSection_comp_hodgeLaplacianSection o hl)
    (greenOperatorZeroSection_comp_hodgeLaplacianSection_comp_greenOperatorZeroSection o hl)

/-! ### The Green operator, the exterior derivative and the codifferential -/

section DegreeOne

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- **The Green operator commutes with the exterior derivative out of degree zero**:
`G (df) = d (G f)` for a function `f`, when one is an intermediate degree. -/
theorem greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero (hl : 0 + (k + 1 + 1) = m)
    (hj : 0 + 1 + 1 + k = m) (hj' : 0 + 1 + (k + 1) = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperator o hj hj' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f) := by
  refine (greenOperator_eq_iff o hj hj').2 ⟨harmonicProjection_mextDerivₗ o hj hj' _, ?_⟩
  -- `Δ (d G f) = d (Δ G f) = d (f - H f) = df`, since harmonic functions are locally constant.
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hj' hl]
  simp

/-- **The Green operator commutes with the codifferential into degree zero**:
`G (d*β) = d* (G β)` for a one-form `β`, when one is an intermediate degree. -/
theorem greenOperatorZero_codifferential (hl : 0 + (k + 1 + 1) = m) (hj : 0 + 1 + 1 + k = m)
    (hj' : 0 + 1 + (k + 1) = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    greenOperatorZero o hl (SmoothForm.codifferential o hj' β) =
      SmoothForm.codifferential o hj' (greenOperator o hj hj' β) := by
  refine (greenOperatorZero_eq_iff o hl).2 ⟨harmonicProjectionZero_codifferential o hl hj' _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hj' (harmonicProjection o hj hj' β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hj' (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hj' hl]
  simp [hH]

end DegreeOne

/-- **The Green operator commutes with the exterior derivative in dimension one**:
`G (df) = d (G f)` for a function `f`, the one-form `df` being a top form. -/
theorem greenOperatorTop_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero (hm : 0 + 1 + 0 = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperatorTop o hm (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f) := by
  obtain rfl : k = 0 := by omega
  refine (greenOperatorTop_eq_iff o hm).2 ⟨harmonicProjectionTop_mextDerivₗ o hm _, ?_⟩
  -- `Δ (d G f) = d (Δ G f) = d (f - H f) = df`, since harmonic functions are closed.
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hm hl]
  simp

/-- **The Green operator commutes with the codifferential in dimension one**:
`G (d*β) = d* (G β)` for a one-form `β`, a top form. -/
theorem greenOperatorZero_codifferential_eq_codifferential_greenOperatorTop
    (hm : 0 + 1 + 0 = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    greenOperatorZero o hl (SmoothForm.codifferential o hm β) =
      SmoothForm.codifferential o hm (greenOperatorTop o hm β) := by
  obtain rfl : k = 0 := by omega
  refine (greenOperatorZero_eq_iff o hl).2 ⟨harmonicProjectionZero_codifferential o hl hm _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hm (harmonicProjectionTop o hm β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hm (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hm hl]
  simp [hH]

/-! ### The Hodge star -/

/-- **The Hodge star intertwines the harmonic projections**: `⋆ (H f) = H (⋆f)` for a function
`f`, where on the right `H` is the harmonic projection of top forms. -/
theorem hodgeStar_harmonicProjectionZero (hm : k + 1 + 0 = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeStar o hl (harmonicProjectionZero o hl f) =
      harmonicProjectionTop o hm (SmoothForm.hodgeStar o hl f) := by
  -- `⋆ f - ⋆ (H f) = ⋆ (d*β) = -d (⋆β)` is exact, and `⋆ (H f)` is harmonic.
  have hl' : 0 + 1 + k = m := by omega
  obtain ⟨β, hβ⟩ := (mem_coexactForms_add_one o hl _).1
    (sub_harmonicProjectionZero_mem_coexactForms o hl f)
  refine (congrArg Subtype.val ((harmonicProjectionTop_eq_iff o hm (η := ⟨_,
    hodgeStar_mem_harmonicForms o hl hm (harmonicProjectionZero o hl f).property⟩)).2 ?_)).symm
  rw [← map_sub, ← hβ, SmoothForm.hodgeStar_codifferential o hl' hl, exactForms_succ]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- **The Hodge star intertwines the Green operators**: `⋆ (G f) = G (⋆f)` for a function `f`,
where on the right `G` is the Green operator of top forms. -/
theorem hodgeStar_greenOperatorZero (hm : k + 1 + 0 = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeStar o hl (greenOperatorZero o hl f) =
      greenOperatorTop o hm (SmoothForm.hodgeStar o hl f) := by
  refine ((greenOperatorTop_eq_iff o hm).2 ⟨Subtype.ext ?_, ?_⟩).symm
  · rw [← hodgeStar_harmonicProjectionZero o hl hm, harmonicProjectionZero_greenOperatorZero,
      Submodule.coe_zero, map_zero, Submodule.coe_zero]
  · rw [← SmoothForm.hodgeStar_hodgeLaplacian o hl hm, hodgeLaplacian_greenOperatorZero, map_sub,
      hodgeStar_harmonicProjectionZero o hl hm]

/-- **The harmonic projection preserves integrals**: `∫_M H f vol = ∫_M f vol`, the top forms
`⋆ (H f) = (H f) vol` and `⋆f = f vol` having the same integral. On a connected manifold, `H f` is
therefore the constant function equal to the mean of `f`. -/
theorem integralTopForm_hodgeStar_harmonicProjectionZero
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1)))
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    integralTopForm o (SmoothForm.hodgeStar o (Nat.zero_add _)
        (harmonicProjectionZero o (Nat.zero_add _) f)).val =
      integralTopForm o (SmoothForm.hodgeStar o (Nat.zero_add _) f).val := by
  rw [hodgeStar_harmonicProjectionZero o _ rfl, integralTopForm_harmonicProjectionTop]

/-! ### The `L²` classes of the harmonic projection and the Green operator -/

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] (hl' : 0 + 1 + k = m)

/-- The `L²` space of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceFunction :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The `L²` harmonic functions are the smooth harmonic functions**: the `L²` class of a smooth
function is weakly closed exactly when the function is harmonic. -/
theorem toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) ∈
      (L2Form.weakExtDeriv o hl').ker ↔ f ∈ harmonicForms o hl := by
  rw [L2Form.toL2Form_mem_ker_weakExtDeriv_iff, mem_harmonicForms_zero_iff, Subtype.ext_iff,
    compactlySupportedForms.coe_mextDerivₗ, compactlySupportedForms.coe_ofCompactSpace,
    ZeroMemClass.coe_zero]

/-- **The `L²` class of a coexact function is orthogonal to the weakly closed functions.** -/
theorem toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms
    {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} (hf : f ∈ coexactForms o hl) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) ∈
      (L2Form.weakExtDeriv o hl').kerᗮ := by
  obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl f).1 hf
  rw [← compactlySupportedForms.codifferential_ofCompactSpace]
  exact L2Form.toL2Form_codifferential_mem_orthogonal_ker_weakExtDeriv o hl' _

/-- **The harmonic projection is the orthogonal projection onto the `L²` harmonic functions**: the
`L²` class of `H f` is the orthogonal projection of the class of `f` onto the weakly closed
functions, the kernel of the Hodge Laplacian `(d_w)† d_w` on `L²` functions
(`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). -/
theorem toL2Form_harmonicProjectionZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (harmonicProjectionZero o hl f)) =
      (L2Form.weakExtDeriv o hl').ker.starProjection
        (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f)) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    ((toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms o hl hl' _).2 (Submodule.coe_mem _))
    ?_).symm
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub]
  exact toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms o hl hl'
    (sub_harmonicProjectionZero_mem_coexactForms o hl f)

/-- **The `L²` class of `G f` is orthogonal to the `L²` harmonic functions**, since `G f` has zero
harmonic projection, so it is coexact. -/
theorem toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (greenOperatorZero o hl f)) ∈
      (L2Form.weakExtDeriv o hl').kerᗮ :=
  toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms o hl hl'
    ((harmonicProjectionZero_eq_zero_iff o hl).1 (harmonicProjectionZero_greenOperatorZero o hl f))

/-- **The `L²` Hodge Laplacian of the class of `G f` is the class of `f - H f`.** The `L²` class of
`G f` lies in the domain of the Hodge Laplacian `(d_w)† d_w` on `L²` functions, which sends it to
the class of `f` minus the class of its harmonic projection. -/
theorem toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (greenOperatorZero o hl f)),
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) -
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
            (harmonicProjectionZero o hl f))) ∈
      (L2Form.weakExtDeriv o hl').adjointComp.graph := by
  have hΔ : compactlySupportedForms.hodgeLaplacian o hl
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
        (greenOperatorZero o hl f)) =
      compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
        (f - harmonicProjectionZero o hl f) :=
    Subtype.ext (by simp)
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub, ← hΔ]
  exact L2Form.toL2Form_mem_graph_adjointComp_weakExtDeriv_zero o hl' hl _

end L2

end TauCeti
