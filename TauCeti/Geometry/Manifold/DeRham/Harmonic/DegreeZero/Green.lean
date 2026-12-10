/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree

/-!
# The harmonic projection and Green operator of functions

Let `M` be a compact oriented Riemannian manifold without boundary, of dimension `m = l + 1 ≥ 1`.
The harmonic projection and the Green operator of the Hodge Laplacian are built in the
intermediate degrees in `TauCeti.Geometry.Manifold.DeRham.Harmonic.Green` and in the top degree in
`TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree`. This file builds them on smooth functions,
the forms of degree zero, where the Hodge Laplacian is `Δ = d*d`, the nonnegative Laplacian
`-div grad`.

**The harmonic projection.** The harmonic functions are the closed, that is the locally constant,
functions, and every smooth function is uniquely a harmonic function plus a coexact function `d*β`
(`TauCeti.isCompl_harmonicForms_coexactForms_zero`). The **harmonic projection**
`H : Ω⁰(M) → ℋ⁰(M)` (`TauCeti.harmonicProjectionZero`) is the projection onto the first summand,
so `H f` is the unique harmonic function with `f - H f` coexact
(`TauCeti.harmonicProjectionZero_eq_iff`), and `H` vanishes exactly on the coexact functions
(`TauCeti.ker_harmonicProjectionZero`). A coexact function is orthogonal to the closed functions,
so `H` is the orthogonal projection onto the harmonic functions for the pairing `∫_M ⟨f, g⟩ vol`
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`).

**The Poisson equation.** A coexact function `d*γ` is `Δβ = d*dβ` for a smooth function `β`
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`). Indeed, by the Hodge
decomposition in degree one (`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`, or
`TauCeti.sub_harmonicProjectionTop_mem_exactForms` when `m = 1`), the one-form `γ` is a coclosed
form plus an exact form `dβ`, so `d*γ = d*dβ`.

**The Green operator.** Hence `Δ` restricts to a linear automorphism of the coexact functions, and
the **Green operator** `G` (`TauCeti.greenOperatorZero`) is its inverse applied to `f - H f`:
`G f` is the unique function with `H (G f) = 0` and `Δ (G f) = f - H f`
(`TauCeti.greenOperatorZero_eq_iff`). So the exact one-form `d (G f)` solves the divergence
equation `d* (d (G f)) = f - H f` (`TauCeti.codifferential_mextDerivₗ_greenOperatorZero`). The
Green operators of degrees zero and one commute with `d` and `d*`: `G (df) = d (G f)` and
`G (d*β) = d* (G β)` (`TauCeti.greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
`TauCeti.greenOperatorZero_codifferential`, and their top-degree forms
`TauCeti.greenOperatorTop_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
`TauCeti.greenOperatorZero_codifferential_eq_codifferential_greenOperatorTop` when `m = 1`).

**The Hodge star.** The Hodge star `⋆ : Ω⁰(M) → Ωᵐ(M)` commutes with `Δ`, so it carries the objects
of this file to those of the top degree: `⋆ (H f) = H (⋆f)` and `⋆ (G f) = G (⋆f)`
(`TauCeti.hodgeStar_harmonicProjectionZero`, `TauCeti.hodgeStar_greenOperatorZero`). In
particular `H` preserves integrals, `∫_M H f vol = ∫_M f vol`
(`TauCeti.integralTopForm_hodgeStar_harmonicProjectionZero`).

## Main definitions

* `TauCeti.harmonicProjectionZero`: the harmonic projection of smooth functions.
* `TauCeti.greenOperatorZero`: the Green operator of the Hodge Laplacian on smooth functions.

## Main results

* `TauCeti.harmonicProjectionZero_eq_iff`, `TauCeti.sub_harmonicProjectionZero_mem_coexactForms`:
  `H f` is the harmonic function with `f - H f` coexact.
* `TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`: `f - H f` is orthogonal to
  the harmonic functions.
* `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`: the Poisson equation `Δβ = f` is
  solvable exactly when `f` is coexact.
* `TauCeti.hodgeLaplacian_greenOperatorZero`, `TauCeti.harmonicProjectionZero_greenOperatorZero`,
  `TauCeti.greenOperatorZero_eq_iff`: `Δ (G f) = f - H f` and `H (G f) = 0`, which characterize
  `G f`.
* `TauCeti.hodgeStar_harmonicProjectionZero`, `TauCeti.hodgeStar_greenOperatorZero`: the Hodge
  star intertwines the objects of degree zero with those of the top degree.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The harmonic projection -/

section Projection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l : ℕ}
  (o : Manifold.Orientation I M (Fin m)) (hl : 0 + (l + 1) = m)

/-- **The harmonic projection** of smooth functions on a compact oriented Riemannian manifold of
positive dimension without boundary: the harmonic component of a function in its Hodge
decomposition `f = h + d*β` (`TauCeti.isCompl_harmonicForms_coexactForms_zero`). It is the
orthogonal projection onto the harmonic functions
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`). -/
def harmonicProjectionZero : SmoothForm I M ℝ 0 →ₗ[ℝ] harmonicForms o hl :=
  (harmonicForms o hl).projectionOnto (coexactForms o hl)
    (isCompl_harmonicForms_coexactForms_zero o hl)

/-- **The harmonic projection vanishes exactly on the coexact functions.** -/
theorem harmonicProjectionZero_eq_zero_iff {f : SmoothForm I M ℝ 0} :
    harmonicProjectionZero o hl f = 0 ↔ f ∈ coexactForms o hl :=
  Submodule.projectionOnto_apply_eq_zero_iff _

/-- The kernel of the harmonic projection is the space of coexact functions. -/
theorem ker_harmonicProjectionZero :
    LinearMap.ker (harmonicProjectionZero o hl) = coexactForms o hl :=
  Submodule.ker_projectionOnto _

/-- **The harmonic projection is the identity on harmonic functions.** -/
@[simp]
theorem harmonicProjectionZero_coe (α : harmonicForms o hl) :
    harmonicProjectionZero o hl α = α :=
  Submodule.projectionOnto_apply_left _ α

/-- **The harmonic projection fixes harmonic functions**, read as smooth functions. -/
theorem coe_harmonicProjectionZero_of_mem {f : SmoothForm I M ℝ 0}
    (hf : f ∈ harmonicForms o hl) : (harmonicProjectionZero o hl f : SmoothForm I M ℝ 0) = f :=
  congrArg Subtype.val (harmonicProjectionZero_coe o hl ⟨f, hf⟩)

/-- The harmonic projection is onto the harmonic functions. -/
theorem harmonicProjectionZero_surjective : Function.Surjective (harmonicProjectionZero o hl) :=
  fun α ↦ ⟨α, harmonicProjectionZero_coe o hl α⟩

/-- The remainder `f - H f` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionZero_sub_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    harmonicProjectionZero o hl (f - harmonicProjectionZero o hl f) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionZero_coe, sub_self]

/-- **A function differs from its harmonic projection by a coexact function.** -/
theorem sub_harmonicProjectionZero_mem_coexactForms (f : SmoothForm I M ℝ 0) :
    f - harmonicProjectionZero o hl f ∈ coexactForms o hl :=
  (harmonicProjectionZero_eq_zero_iff o hl).1
    (harmonicProjectionZero_sub_harmonicProjectionZero o hl f)

/-- **Characterization of the harmonic projection**: `H f` is the harmonic function `η` such that
`f - η` is coexact. -/
theorem harmonicProjectionZero_eq_iff {f : SmoothForm I M ℝ 0} {η : harmonicForms o hl} :
    harmonicProjectionZero o hl f = η ↔ f - η ∈ coexactForms o hl := by
  rw [← harmonicProjectionZero_eq_zero_iff, LinearMap.map_sub, harmonicProjectionZero_coe,
    sub_eq_zero]

/-- **Functions differing by a coexact function have the same harmonic projection**, and
conversely. -/
theorem harmonicProjectionZero_eq_harmonicProjectionZero_iff {f g : SmoothForm I M ℝ 0} :
    harmonicProjectionZero o hl f = harmonicProjectionZero o hl g ↔ f - g ∈ coexactForms o hl := by
  rw [← sub_eq_zero, ← LinearMap.map_sub, harmonicProjectionZero_eq_zero_iff]

/-- **Harmonic projections are harmonic**: `Δ (H f) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (harmonicProjectionZero o hl f) = 0 :=
  (mem_harmonicForms o hl _).1 (Submodule.coe_mem _)

/-- **Harmonic projections are locally constant**: `d (H f) = 0`. -/
@[simp]
theorem mextDerivₗ_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    mextDerivₗ I 0 (harmonicProjectionZero o hl f : SmoothForm I M ℝ 0) = 0 :=
  (mem_harmonicForms_zero_iff o hl _).1 (Submodule.coe_mem _)

/-- **Coexact functions have zero harmonic projection.** -/
@[simp]
theorem harmonicProjectionZero_codifferential (hl' : 0 + 1 + l = m)
    (β : SmoothForm I M ℝ (0 + 1)) :
    harmonicProjectionZero o hl (SmoothForm.codifferential o hl' β) = 0 :=
  (harmonicProjectionZero_eq_zero_iff o hl).2 ((mem_coexactForms_add_one o hl _).2 ⟨β, rfl⟩)

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ f) = H (d* (df)) = 0`. -/
@[simp]
theorem harmonicProjectionZero_hodgeLaplacian (f : SmoothForm I M ℝ 0) :
    harmonicProjectionZero o hl (SmoothForm.hodgeLaplacian o hl f) = 0 := by
  rw [SmoothForm.hodgeLaplacian_zero_add_one o hl (by omega),
    harmonicProjectionZero_codifferential]

/-- **`f - H f` is orthogonal to the harmonic functions**: for every smooth function `f` and
harmonic function `η`, `∫_M ⟨f - H f, η⟩ vol = 0`. So the harmonic projection is the orthogonal
projection onto the harmonic functions. -/
theorem integralTopForm_inner_sub_harmonicProjectionZero_eq_zero (f : SmoothForm I M ℝ 0)
    (η : harmonicForms o hl) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
      ((f - harmonicProjectionZero o hl f : SmoothForm I M ℝ 0).val x)
      ((η : SmoothForm I M ℝ 0).val x) • riemannianVolumeForm o x) = 0 := by
  obtain ⟨β, hβ⟩ := (mem_coexactForms_add_one o hl _).1
    (sub_harmonicProjectionZero_mem_coexactForms o hl f)
  rw [← hβ]
  simp_rw [alternatingFormInner_comm (V := TangentSpace I _) (k := 0)
    ((SmoothForm.codifferential o _ β).val _)]
  exact SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero o _
    ((mem_harmonicForms_zero_iff o hl _).1 η.property) β
    (.inl (by simp [compactlySupportedForms_eq_top]))

end Projection

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hl : 0 + (l + 1) = m)

/-! ### The Poisson equation -/

/-- A one-form is a coclosed form plus an exact form `dβ`, by the Hodge decomposition in degree
one, or in the top degree when `m = 1`. -/
private theorem exists_codifferential_sub_mextDerivₗ_eq_zero (hl' : 0 + 1 + l = m)
    (γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      SmoothForm.codifferential o hl' (γ - mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 β) = 0 := by
  rcases l with _ | l
  · -- In dimension one, `γ = H γ + dβ` with `H γ` a harmonic, hence coclosed, top form.
    obtain ⟨β, hβ⟩ := (exactForms_succ _ 0).le (sub_harmonicProjectionTop_mem_exactForms o hl' γ)
    refine ⟨β, ?_⟩
    rw [hβ, sub_sub_cancel]
    exact codifferential_eq_zero_of_mem_harmonicForms o hl' (Submodule.coe_mem _)
  · -- Otherwise `γ = h + dβ + d*ε` by the Hodge decomposition in the intermediate degree one.
    have hl₁ : 0 + 1 + (l + 1) = m := by omega
    obtain ⟨hd, hhd, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_exactForms_sup_coexactForms_eq_top o hl₁).ge
        (Submodule.mem_top (x := γ)))
    obtain ⟨h, hh, d, hd', rfl⟩ := Submodule.mem_sup.1 hhd
    obtain ⟨β, rfl⟩ := (exactForms_succ _ 0).le hd'
    refine ⟨β, ?_⟩
    rw [add_right_comm, add_sub_cancel_right, map_add,
      codifferential_eq_zero_of_mem_harmonicForms o hl' hh,
      codifferential_eq_zero_of_mem_coexactForms o hl' hc, add_zero]

/-- **Solvability of the Poisson equation for functions.** On a compact oriented Riemannian
manifold of positive dimension without boundary, a smooth function is the Hodge Laplacian
`Δβ = d*dβ` of a smooth function exactly when its harmonic projection vanishes, that is when it is
coexact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionZero :
    LinearMap.range (SmoothForm.hodgeLaplacian o hl) =
      LinearMap.ker (harmonicProjectionZero o hl) := by
  have hl' : 0 + 1 + l = m := by omega
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨β, rfl⟩
    exact harmonicProjectionZero_hodgeLaplacian o hl β
  · -- `f = d*γ` and `γ - dβ` is coclosed, so `f = d*dβ = Δβ`.
    rw [ker_harmonicProjectionZero, mem_coexactForms_add_one o hl] at hf
    obtain ⟨γ, rfl⟩ := hf
    obtain ⟨β, hβ⟩ := exists_codifferential_sub_mextDerivₗ_eq_zero o hl' γ
    rw [map_sub, sub_eq_zero] at hβ
    exact ⟨β, by rw [SmoothForm.hodgeLaplacian_zero_add_one o hl hl', ← hβ]⟩

/-- **The Poisson equation for functions**: for every smooth function `f` there is a smooth
function `β` with `Δβ = f - H f`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjectionZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      SmoothForm.hodgeLaplacian o hl β = f - harmonicProjectionZero o hl f :=
  (range_hodgeLaplacian_eq_ker_harmonicProjectionZero o hl).ge
    (harmonicProjectionZero_sub_harmonicProjectionZero o hl f)

/-- **A function with zero harmonic projection and zero Hodge Laplacian vanishes**: such a
function is harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionZero_eq_zero
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hΔ : SmoothForm.hodgeLaplacian o hl β = 0) (hH : harmonicProjectionZero o hl β = 0) :
    β = 0 := by
  rw [← coe_harmonicProjectionZero_of_mem o hl ((mem_harmonicForms o hl β).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian `Δ = d*d` on smooth functions of a compact
oriented Riemannian manifold of positive dimension without boundary: `G f` is the unique smooth
function with zero harmonic projection and `Δ (G f) = f - H f` (`TauCeti.greenOperatorZero_eq_iff`).
It is the Green operator `LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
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

/-- **The Green operator takes values orthogonal to the harmonic functions**: `H (G f) = 0`. -/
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

/-- **Characterization of the Green operator**: `G f` is the unique smooth function `β` with zero
harmonic projection and `Δβ = f - H f`. -/
theorem greenOperatorZero_eq_iff {f β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = β ↔
      harmonicProjectionZero o hl β = 0 ∧
        SmoothForm.hodgeLaplacian o hl β = f - harmonicProjectionZero o hl f :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic
functions**: `G (Δ β) = β - H β`. -/
@[simp]
theorem greenOperatorZero_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperatorZero o hl (SmoothForm.hodgeLaplacian o hl β) =
      β - harmonicProjectionZero o hl β :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ β

/-- **The Green operator vanishes exactly on the harmonic functions.** -/
theorem greenOperatorZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = 0 ↔ f ∈ harmonicForms o hl :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The Green operator kills harmonic functions. -/
@[simp]
theorem greenOperatorZero_coe (α : harmonicForms o hl) :
    greenOperatorZero o hl (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = 0 :=
  (greenOperatorZero_eq_zero_iff o hl).2 α.property

/-- The kernel of the Green operator is the space of harmonic functions. -/
theorem ker_greenOperatorZero : LinearMap.ker (greenOperatorZero o hl) = harmonicForms o hl :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The range of the Green operator is the kernel of the harmonic projection, the coexact
functions. -/
theorem range_greenOperatorZero :
    LinearMap.range (greenOperatorZero o hl) = LinearMap.ker (harmonicProjectionZero o hl) :=
  LinearMap.range_greenOperator _ _ _ _ _

/-- **The divergence equation**: the exact one-form `d (G f)` satisfies
`d* (d (G f)) = Δ (G f) = f - H f`. -/
@[simp]
theorem codifferential_mextDerivₗ_greenOperatorZero (hl' : 0 + 1 + l = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.codifferential o hl'
        (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f)) =
      f - harmonicProjectionZero o hl f := by
  rw [← SmoothForm.hodgeLaplacian_zero_add_one o hl hl', hodgeLaplacian_greenOperatorZero]

/-! ### The Green operators of degrees zero and one -/

section DegreeOne

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- **The Green operator commutes with the exterior derivative out of degree zero**:
`G (df) = d (G f)` for a function `f`, when one is an intermediate degree. -/
theorem greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero {j : ℕ}
    (hj : 0 + 1 + 1 + j = m) (hj' : 0 + 1 + (j + 1) = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperator o hj hj' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f) := by
  obtain rfl : l = j + 1 := by omega
  refine (greenOperator_eq_iff o hj hj').2 ⟨harmonicProjection_mextDerivₗ o hj hj' _, ?_⟩
  -- `Δ (d G f) = d (Δ G f) = d (f - H f) = df`, since harmonic functions are closed.
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hj' hl]
  simp

/-- **The Green operator commutes with the codifferential into degree zero**:
`G (d*β) = d* (G β)` for a one-form `β`, when one is an intermediate degree. -/
theorem greenOperatorZero_codifferential {j : ℕ} (hj : 0 + 1 + 1 + j = m)
    (hj' : 0 + 1 + (j + 1) = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    greenOperatorZero o hl (SmoothForm.codifferential o hj' β) =
      SmoothForm.codifferential o hj' (greenOperator o hj hj' β) := by
  obtain rfl : l = j + 1 := by omega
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
  obtain rfl : l = 0 := by omega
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
  obtain rfl : l = 0 := by omega
  refine (greenOperatorZero_eq_iff o hl).2 ⟨harmonicProjectionZero_codifferential o hl hm _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hm (harmonicProjectionTop o hm β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hm (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hm hl]
  simp [hH]

/-! ### The Hodge star -/

/-- **The Hodge star intertwines the harmonic projections**: `⋆ (H f) = H (⋆f)` for a function
`f`, where on the right `H` is the harmonic projection of top forms. -/
theorem hodgeStar_harmonicProjectionZero (hm : l + 1 + 0 = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeStar o hl (harmonicProjectionZero o hl f) =
      harmonicProjectionTop o hm (SmoothForm.hodgeStar o hl f) := by
  -- `⋆ f - ⋆ (H f) = ⋆ (d*β) = -d (⋆β)` is exact, and `⋆ (H f)` is harmonic.
  have hl' : 0 + 1 + l = m := by omega
  obtain ⟨β, hβ⟩ := (mem_coexactForms_add_one o hl _).1
    (sub_harmonicProjectionZero_mem_coexactForms o hl f)
  refine (congrArg Subtype.val ((harmonicProjectionTop_eq_iff o hm (η := ⟨_,
    hodgeStar_mem_harmonicForms o hl hm (harmonicProjectionZero o hl f).property⟩)).2 ?_)).symm
  rw [← map_sub, ← hβ, SmoothForm.hodgeStar_codifferential o hl' hl, exactForms_succ]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- **The Hodge star intertwines the Green operators**: `⋆ (G f) = G (⋆f)` for a function `f`,
where on the right `G` is the Green operator of top forms. -/
theorem hodgeStar_greenOperatorZero (hm : l + 1 + 0 = m)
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
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (l + 1)))
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    integralTopForm o (SmoothForm.hodgeStar o (Nat.zero_add _)
        (harmonicProjectionZero o (Nat.zero_add _) f)).val =
      integralTopForm o (SmoothForm.hodgeStar o (Nat.zero_add _) f).val := by
  rw [hodgeStar_harmonicProjectionZero o _ rfl, integralTopForm_harmonicProjectionTop]

end TauCeti
