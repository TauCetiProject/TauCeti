/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
public import TauCeti.LinearAlgebra.End.GroupInverse
public import TauCeti.LinearAlgebra.LinearMap.GreenOperator

/-!
# The Green operator and the coexact primitive of an exact form

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of dimension
`m = k + 2 + l`, so that `k + 1` is an intermediate degree. The Hodge Laplacian `Δ = d*d + dd*` of
smooth `(k + 1)`-forms has the harmonic forms as kernel, and its image is the kernel of the
harmonic projection `H` (`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjection`). So `Δ`
restricts to a linear automorphism of the forms with zero harmonic projection, and the **Green
operator** `G` (`TauCeti.greenOperator`) is its inverse applied to `φ - H φ`: `G φ` is the unique
smooth form with `H (G φ) = 0` and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperator_eq_iff`). In other
words `H + ΔG` is the identity, `G` inverts `Δ` on the orthogonal complement of the harmonic forms
(`TauCeti.greenOperator_hodgeLaplacian`), and `G` vanishes exactly on the harmonic forms
(`TauCeti.greenOperator_eq_zero_iff`).

The **primitive selector** `S = d* ∘ G` (`TauCeti.primitiveSelector`) sends smooth `(k + 1)`-forms
to coexact `k`-forms. It is a linear right inverse of the exterior derivative on exact forms:
`d (S η) = η` when `η` is exact (`TauCeti.mextDerivₗ_primitiveSelector_of_mem_exactForms`), and
`S η` is the only coexact primitive of `η` (`TauCeti.primitiveSelector_eq_of_mem_coexactForms`).
More generally `d (S φ) = φ - H φ` for every closed `φ`
(`TauCeti.mextDerivₗ_primitiveSelector_of_mem_closedForms`). Indeed `dSφ = dd*Gφ = ΔGφ - d*dGφ`,
and `d*dGφ = (φ - H φ) - dd*Gφ` is closed and coexact, hence zero. This linear choice of
primitives is what Moser's argument uses to turn a path of cohomologous closed forms into a
time-dependent vector field.

**On sections.** Read on the smooth sections of the form bundles `Λʲ T*M`, as the Hodge Laplacian
`TauCeti.hodgeLaplacianSection` and the codifferential `TauCeti.codifferentialSection` are, the
Green operator and the primitive selector are `TauCeti.greenOperatorSection` and
`TauCeti.primitiveSelectorSection`. There `G` commutes with `Δ`, and `Δ G Δ = Δ` and `G Δ G = G`,
so `G` is the group inverse `Δ^#` of `Δ` (`TauCeti.groupInverse_hodgeLaplacianSection`). This is
the form in which `G` and `S` enter the calculus of pseudodifferential operators, where `S` has
order `-1`
(`complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators`
in the namespace `TauCeti`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge`): that is the
source of the Sobolev estimates of `S` which Moser's argument for smooth families needs.

## Main definitions

* `TauCeti.greenOperator`: the Green operator of the Hodge Laplacian on smooth forms.
* `TauCeti.primitiveSelector`: the primitive selector `S = d* ∘ G`.
* `TauCeti.greenOperatorSection`, `TauCeti.primitiveSelectorSection`: the same operators on the
  smooth sections of the form bundles.

## Main results

* `TauCeti.hodgeLaplacian_greenOperator`, `TauCeti.harmonicProjection_greenOperator`,
  `TauCeti.greenOperator_eq_iff`: `Δ (G φ) = φ - H φ` and `H (G φ) = 0`, which characterize `G φ`.
* `TauCeti.greenOperator_hodgeLaplacian`: `G (Δ β) = β - H β`.
* `TauCeti.greenOperator_eq_zero_iff`: `G φ = 0` exactly when `φ` is harmonic.
* `TauCeti.greenOperator_mextDerivₗ`, `TauCeti.greenOperator_codifferential`: `G` commutes with
  `d` and with `d*`.
* `TauCeti.toL2Form_greenOperator_mem_orthogonal_harmonicSpace`,
  `TauCeti.toL2Form_greenOperator_mem_graph_hodgeLaplacian`: the `L²` class of `G φ` is
  orthogonal to the `L²` harmonic space, and the Hodge Laplacian on `L²` forms sends it to the
  class of `φ - H φ`; so it is the `L²` solution of the Poisson equation `Δ w = φ - H φ` orthogonal
  to the harmonic forms.
* `TauCeti.mextDerivₗ_primitiveSelector_of_mem_closedForms`,
  `TauCeti.mextDerivₗ_primitiveSelector_of_mem_exactForms`: `d (S φ) = φ - H φ` for closed `φ`,
  and `d (S η) = η` for exact `η`.
* `TauCeti.primitiveSelector_eq_of_mem_coexactForms`: `S η` is the unique coexact primitive of an
  exact form `η`.
* `TauCeti.groupInverse_hodgeLaplacianSection`: on sections, `G` is the group inverse of `Δ`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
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
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian on smooth `(k + 1)`-forms of a compact oriented
Riemannian manifold without boundary, in an intermediate degree: `G φ` is the unique smooth form
with zero harmonic projection and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperator_eq_iff`). It is the
Green operator `LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
def greenOperator :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) :=
  (SmoothForm.hodgeLaplacian o hkl').greenOperator (harmonicProjection o hkl hkl')
    (fun _ ↦ coe_harmonicProjection_of_mem o hkl hkl')
    (Submodule.ext fun φ ↦ LinearMap.mem_ker.trans (mem_harmonicForms o hkl' φ).symm)
    (range_hodgeLaplacian_eq_ker_harmonicProjection o hkl hkl')

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G φ) = φ - H φ`. -/
@[simp]
theorem hodgeLaplacian_greenOperator (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hkl' (greenOperator o hkl hkl' φ) =
      φ - harmonicProjection o hkl hkl' φ :=
  LinearMap.apply_greenOperator _ _ _ _ _ φ

/-- **The Green operator takes values orthogonal to the harmonic forms**: `H (G φ) = 0`. -/
@[simp]
theorem harmonicProjection_greenOperator (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjection o hkl hkl' (greenOperator o hkl hkl' φ) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ φ

/-- **The Hodge decomposition `φ = H φ + Δ (G φ)`.** -/
theorem harmonicProjection_add_hodgeLaplacian_greenOperator
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjection o hkl hkl' φ +
      SmoothForm.hodgeLaplacian o hkl' (greenOperator o hkl hkl' φ) = φ := by
  rw [hodgeLaplacian_greenOperator, add_sub_cancel]

/-- **Characterization of the Green operator**: `G φ` is the unique smooth form `β` with zero
harmonic projection and `Δβ = φ - H φ`. -/
theorem greenOperator_eq_iff {φ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperator o hkl hkl' φ = β ↔
      harmonicProjection o hkl hkl' β = 0 ∧
        SmoothForm.hodgeLaplacian o hkl' β = φ - harmonicProjection o hkl hkl' φ :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic forms**:
`G (Δ β) = β - H β`. -/
@[simp]
theorem greenOperator_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperator o hkl hkl' (SmoothForm.hodgeLaplacian o hkl' β) =
      β - harmonicProjection o hkl hkl' β :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ β

/-- **The Green operator vanishes exactly on the harmonic forms.** -/
theorem greenOperator_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperator o hkl hkl' φ = 0 ↔ φ ∈ harmonicForms o hkl' :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The Green operator kills harmonic forms. -/
@[simp]
theorem greenOperator_coe (α : harmonicForms o hkl') :
    greenOperator o hkl hkl' (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 :=
  (greenOperator_eq_zero_iff o hkl hkl').2 α.property

/-- The kernel of the Green operator is the space of harmonic forms. -/
theorem ker_greenOperator : LinearMap.ker (greenOperator o hkl hkl') = harmonicForms o hkl' :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The range of the Green operator is the kernel of the harmonic projection, the forms
orthogonal to all harmonic forms. -/
theorem range_greenOperator :
    LinearMap.range (greenOperator o hkl hkl') = LinearMap.ker (harmonicProjection o hkl hkl') :=
  LinearMap.range_greenOperator _ _ _ _ _

/-- **The Green operator commutes with the exterior derivative**: `G (dα) = d (G α)`, when both
`k + 1` and `k + 2` are intermediate degrees. -/
theorem greenOperator_mextDerivₗ {l' : ℕ} (hkl₂ : k + 1 + 1 + 1 + l' = m)
    (hkl₂' : k + 1 + 1 + (l' + 1) = m) (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperator o hkl₂ hkl₂' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) α) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) (greenOperator o hkl hkl' α) := by
  obtain rfl : l = l' + 1 := by omega
  refine (greenOperator_eq_iff o hkl₂ hkl₂').2 ⟨harmonicProjection_mextDerivₗ o hkl₂ hkl₂' _, ?_⟩
  -- `Δ (d G α) = d (Δ G α) = d (α - H α) = dα`, since harmonic forms are closed.
  have hH : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) (harmonicProjection o hkl hkl' α) = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (harmonicForms_le_closedForms o hkl' (Submodule.coe_mem _))
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hkl₂' hkl']
  simp [hH]

/-- **The Green operator commutes with the codifferential**: `G (d*β) = d* (G β)`, when both
`k + 1` and `k + 2` are intermediate degrees. -/
theorem greenOperator_codifferential {l' : ℕ} (hkl₂ : k + 1 + 1 + 1 + l' = m)
    (hkl₂' : k + 1 + 1 + (l' + 1) = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1 + 1)) :
    greenOperator o hkl hkl' (SmoothForm.codifferential o hkl β) =
      SmoothForm.codifferential o hkl (greenOperator o hkl₂ hkl₂' β) := by
  obtain rfl : l = l' + 1 := by omega
  refine (greenOperator_eq_iff o hkl hkl').2 ⟨harmonicProjection_codifferential o hkl hkl' _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hkl (harmonicProjection o hkl₂ hkl₂' β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hkl (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hkl hkl']
  simp [hH]

/-! ### The `L²` class of the Green operator -/

section L2

/-- The `L²` space of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceGreenOperator :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The `L²` class of `G φ` is orthogonal to the `L²` harmonic space**, since `H (G φ) = 0`. -/
theorem toL2Form_greenOperator_mem_orthogonal_harmonicSpace
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperator o hkl hkl' φ)) ∈ (L2Form.harmonicSpace o hkl)ᗮ := by
  rw [← Submodule.starProjection_apply_eq_zero_iff, ← toL2Form_harmonicProjection o hkl hkl',
    harmonicProjection_greenOperator, ZeroMemClass.coe_zero, map_zero, map_zero]

/-- **The `L²` Hodge Laplacian of the class of `G φ` is the class of `φ - H φ`.** The `L²` class of
`G φ` lies in the domain of the Hodge Laplacian on `L²` forms (`TauCeti.L2Form.hodgeLaplacian`),
which sends it to the class of `φ` minus the class of its harmonic projection. -/
theorem toL2Form_greenOperator_mem_graph_hodgeLaplacian
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperator o hkl hkl' φ)),
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) -
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (harmonicProjection o hkl hkl' φ))) ∈
      (L2Form.hodgeLaplacian o hkl).graph := by
  have hΔ : compactlySupportedForms.hodgeLaplacian o hkl'
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (greenOperator o hkl hkl' φ)) =
      compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ -
        compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (harmonicProjection o hkl hkl' φ) :=
    Subtype.ext (by simp)
  rw [← map_sub, ← hΔ]
  exact L2Form.toL2Form_mem_graph_hodgeLaplacian o hkl hkl' _

end L2

/-! ### The primitive selector -/

/-- **The primitive selector** `S = d* ∘ G`, from smooth `(k + 1)`-forms to coexact `k`-forms on a
compact oriented Riemannian manifold without boundary, in an intermediate degree. It is a linear
right inverse of the exterior derivative on exact forms
(`TauCeti.mextDerivₗ_primitiveSelector_of_mem_exactForms`). -/
def primitiveSelector :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k :=
  SmoothForm.codifferential o hkl' ∘ₗ greenOperator o hkl hkl'

/-- The primitive selector is `S φ = d* (G φ)`. -/
theorem primitiveSelector_apply (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelector o hkl hkl' φ =
      SmoothForm.codifferential o hkl' (greenOperator o hkl hkl' φ) :=
  (rfl)

/-- The primitive selector takes coexact values. -/
theorem primitiveSelector_mem_coexactForms (hkl'' : k + (l + 1 + 1) = m)
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelector o hkl hkl' φ ∈ coexactForms o hkl'' :=
  (mem_coexactForms_add_one o hkl'' _).2 ⟨_, (primitiveSelector_apply o hkl hkl' φ).symm⟩

/-- The primitive selector kills harmonic forms. -/
@[simp]
theorem primitiveSelector_coe (α : harmonicForms o hkl') :
    primitiveSelector o hkl hkl' (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 := by
  rw [primitiveSelector_apply, greenOperator_coe, map_zero]

/-- **The primitive selector vanishes on coexact forms**: `S (d*β) = d* d* (G β) = 0`, when `k + 2`
is also an intermediate degree. -/
theorem primitiveSelector_codifferential {l' : ℕ} (hkl₂ : k + 1 + 1 + 1 + l' = m)
    (hkl₂' : k + 1 + 1 + (l' + 1) = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1 + 1)) :
    primitiveSelector o hkl hkl' (SmoothForm.codifferential o hkl β) = 0 := by
  rw [primitiveSelector_apply, greenOperator_codifferential o hkl hkl' hkl₂ hkl₂',
    SmoothForm.codifferential_codifferential]

/-- **The primitive selector of a closed form**: if `φ` is closed, then `d (S φ) = φ - H φ`. -/
theorem mextDerivₗ_primitiveSelector_of_mem_closedForms
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelector o hkl hkl' φ) =
      φ - harmonicProjection o hkl hkl' φ := by
  have hΔ := hodgeLaplacian_greenOperator o hkl hkl' φ
  rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl' hkl] at hΔ
  -- The coexact summand `d*dGφ = (φ - H φ) - dd*Gφ` is closed, hence zero.
  have hc : SmoothForm.codifferential o hkl
      (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) (greenOperator o hkl hkl' φ)) = 0 := by
    refine Submodule.disjoint_def.1 (disjoint_closedForms_coexactForms o hkl') _ ?_
      ((mem_coexactForms_add_one o hkl' _).2 ⟨_, rfl⟩)
    rw [eq_sub_of_add_eq hΔ]
    refine sub_mem (sub_mem hφ (harmonicForms_le_closedForms o hkl' (Submodule.coe_mem _)))
      (exactForms_le_closedForms 𝓘(ℝ, CoordinateSpace n) (k + 1) ?_)
    rw [exactForms_succ]
    exact ⟨_, rfl⟩
  rw [primitiveSelector_apply, ← hΔ, hc, zero_add]

/-- **The primitive selector is a right inverse of `d` on exact forms**: if `η` is exact, then
`d (S η) = η`. -/
theorem mextDerivₗ_primitiveSelector_of_mem_exactForms
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hη : η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelector o hkl hkl' η) = η := by
  rw [mextDerivₗ_primitiveSelector_of_mem_closedForms o hkl hkl'
    (exactForms_le_closedForms 𝓘(ℝ, CoordinateSpace n) (k + 1) hη)]
  rw [exactForms_succ] at hη
  obtain ⟨α, rfl⟩ := hη
  rw [harmonicProjection_mextDerivₗ, Submodule.coe_zero, sub_zero]

/-- **Uniqueness of the coexact primitive**: a coexact primitive `β` of `η`, so that `η = dβ` is
exact, is `S η`. -/
theorem primitiveSelector_eq_of_mem_coexactForms (hkl'' : k + (l + 1 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k} (hβ : β ∈ coexactForms o hkl'')
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k β = η) :
    primitiveSelector o hkl hkl' η = β := by
  have hη : η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
    rw [exactForms_succ]
    exact ⟨β, hdβ⟩
  -- The difference `S η - β` is closed and coexact, hence zero.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (disjoint_closedForms_coexactForms o hkl'') _ ?_
    (sub_mem (primitiveSelector_mem_coexactForms o hkl hkl' hkl'' η) hβ)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub,
    mextDerivₗ_primitiveSelector_of_mem_exactForms o hkl hkl' hη, hdβ, sub_self]

/-- **A form is exact exactly when it is the differential of its primitive selector.** -/
theorem mextDerivₗ_primitiveSelector_eq_self_iff
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelector o hkl hkl' η) = η ↔
      η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  refine ⟨fun h ↦ ?_, mextDerivₗ_primitiveSelector_of_mem_exactForms o hkl hkl'⟩
  rw [exactForms_succ]
  exact ⟨_, h⟩

/-! ### The Green operator and the primitive selector on sections -/

section Section

/-- **The Green operator on sections**: the Green operator `TauCeti.greenOperator` of smooth
`(k + 1)`-forms, read on the smooth sections of the bundle `Λᵏ⁺¹ T*M`, as the Hodge Laplacian
`TauCeti.hodgeLaplacianSection` is. -/
def greenOperatorSection :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ :=
  (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) (k + 1)).conj
    (greenOperator o hkl hkl')

/-- The section `G s` is the Green operator of the smooth form `s`. -/
@[simp]
theorem ofContMDiffSection_greenOperatorSection
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (greenOperatorSection o hkl hkl' s) =
      greenOperator o hkl hkl' (SmoothBundleForm.ofContMDiffSection s) := by
  simp [greenOperatorSection, LinearEquiv.conj_apply]

/-- **The primitive selector on sections** `S = d* ∘ G`: the primitive selector
`TauCeti.primitiveSelector` of smooth `(k + 1)`-forms, read on the smooth sections of the form
bundles. -/
def primitiveSelectorSection :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ :=
  codifferentialSection o hkl' ∘ₗ greenOperatorSection o hkl hkl'

/-- The primitive selector on sections is `S = d* ∘ G`. -/
theorem primitiveSelectorSection_def :
    primitiveSelectorSection o hkl hkl' =
      codifferentialSection o hkl' ∘ₗ greenOperatorSection o hkl hkl' :=
  (rfl)

/-- The section `S s` is the primitive selector of the smooth form `s`. -/
@[simp]
theorem ofContMDiffSection_primitiveSelectorSection
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (primitiveSelectorSection o hkl hkl' s) =
      primitiveSelector o hkl hkl' (SmoothBundleForm.ofContMDiffSection s) := by
  simp [primitiveSelectorSection, primitiveSelector_apply]

/-- **The Green operator commutes with the Hodge Laplacian** on sections: both `Δ G` and `G Δ` are
`1 - H`. -/
theorem commute_hodgeLaplacianSection_greenOperatorSection :
    Commute (hodgeLaplacianSection o hkl') (greenOperatorSection o hkl hkl') :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, greenOperator_hodgeLaplacian]

/-- **`Δ G Δ = Δ`** on sections, since `Δ` kills the harmonic projection. -/
theorem hodgeLaplacianSection_comp_greenOperatorSection_comp_hodgeLaplacianSection :
    hodgeLaplacianSection o hkl' ∘ₗ greenOperatorSection o hkl hkl' ∘ₗ
      hodgeLaplacianSection o hkl' = hodgeLaplacianSection o hkl' :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, hodgeLaplacian_harmonicProjection]

/-- **`G Δ G = G`** on sections, since `G` kills the harmonic projection. -/
theorem greenOperatorSection_comp_hodgeLaplacianSection_comp_greenOperatorSection :
    greenOperatorSection o hkl hkl' ∘ₗ hodgeLaplacianSection o hkl' ∘ₗ
      greenOperatorSection o hkl hkl' = greenOperatorSection o hkl hkl' :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection]

/-- The range and the kernel of the Hodge Laplacian on the smooth sections of `Λᵏ⁺¹ T*M` are
complementary, as the Green operator shows. -/
theorem isCompl_range_ker_hodgeLaplacianSection :
    IsCompl (LinearMap.range (hodgeLaplacianSection o hkl'))
      (LinearMap.ker (hodgeLaplacianSection o hkl')) := by
  have hkl : k + 1 + 1 + l = m := by omega
  exact LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorSection o hkl hkl')
    (hodgeLaplacianSection_comp_greenOperatorSection_comp_hodgeLaplacianSection o hkl hkl')

/-- **The Green operator is the group inverse of the Hodge Laplacian** on the smooth sections of
`Λᵏ⁺¹ T*M`: it vanishes on the harmonic sections and inverts `Δ` on its range. -/
theorem groupInverse_hodgeLaplacianSection
    (h : IsCompl (LinearMap.range (hodgeLaplacianSection o hkl'))
      (LinearMap.ker (hodgeLaplacianSection o hkl'))) :
    (hodgeLaplacianSection o hkl').groupInverse h = greenOperatorSection o hkl hkl' :=
  LinearMap.groupInverse_eq_of_commute h
    (commute_hodgeLaplacianSection_greenOperatorSection o hkl hkl')
    (hodgeLaplacianSection_comp_greenOperatorSection_comp_hodgeLaplacianSection o hkl hkl')
    (greenOperatorSection_comp_hodgeLaplacianSection_comp_greenOperatorSection o hkl hkl')

end Section

end TauCeti
