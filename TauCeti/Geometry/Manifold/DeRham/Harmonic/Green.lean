/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem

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

## Main definitions

* `TauCeti.greenOperator`: the Green operator of the Hodge Laplacian on smooth forms.
* `TauCeti.primitiveSelector`: the primitive selector `S = d* ∘ G`.

## Main results

* `TauCeti.hodgeLaplacian_greenOperator`, `TauCeti.harmonicProjection_greenOperator`,
  `TauCeti.greenOperator_eq_iff`: `Δ (G φ) = φ - H φ` and `H (G φ) = 0`, which characterize `G φ`.
* `TauCeti.greenOperator_hodgeLaplacian`: `G (Δ β) = β - H β`.
* `TauCeti.greenOperator_eq_zero_iff`: `G φ = 0` exactly when `φ` is harmonic.
* `TauCeti.greenOperator_mextDerivₗ`, `TauCeti.greenOperator_codifferential`: `G` commutes with
  `d` and with `d*`.
* `TauCeti.mextDerivₗ_primitiveSelector_of_mem_closedForms`,
  `TauCeti.mextDerivₗ_primitiveSelector_of_mem_exactForms`: `d (S φ) = φ - H φ` for closed `φ`,
  and `d (S η) = η` for exact `η`.
* `TauCeti.primitiveSelector_eq_of_mem_coexactForms`: `S η` is the unique coexact primitive of an
  exact form `η`.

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

/-- The Hodge Laplacian, restricted to the forms with zero harmonic projection. -/
private def hodgeLaplacianKer :
    LinearMap.ker (harmonicProjection o hkl hkl') →ₗ[ℝ]
      LinearMap.ker (harmonicProjection o hkl hkl') :=
  (SmoothForm.hodgeLaplacian o hkl').restrict fun β _ ↦
    LinearMap.mem_ker.2 (harmonicProjection_hodgeLaplacian o hkl hkl' β)

/-- The Hodge Laplacian is a linear automorphism of the forms with zero harmonic projection. -/
private theorem bijective_hodgeLaplacianKer :
    Function.Bijective (hodgeLaplacianKer o hkl hkl') := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun β hβ ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · exact eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjection_eq_zero o hkl hkl'
      (congrArg Subtype.val hβ) (LinearMap.mem_ker.1 β.property)
  · -- A solution `β` of `Δβ = ψ` corrected by its harmonic part `H β`.
    obtain ⟨β, hβ⟩ : (ψ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) ∈
        LinearMap.range (SmoothForm.hodgeLaplacian o hkl') := by
      rw [range_hodgeLaplacian_eq_ker_harmonicProjection o hkl hkl']
      exact ψ.property
    refine ⟨⟨β - harmonicProjection o hkl hkl' β, LinearMap.mem_ker.2
      (harmonicProjection_sub_harmonicProjection o hkl hkl' β)⟩, Subtype.ext ?_⟩
    have hH : SmoothForm.hodgeLaplacian o hkl' (harmonicProjection o hkl hkl' β) = 0 :=
      (mem_harmonicForms o hkl' _).1 (Submodule.coe_mem _)
    simp [hodgeLaplacianKer, hH, hβ]

/-- The Hodge Laplacian as a linear automorphism of the forms with zero harmonic projection. -/
private def hodgeLaplacianKerEquiv :
    LinearMap.ker (harmonicProjection o hkl hkl') ≃ₗ[ℝ]
      LinearMap.ker (harmonicProjection o hkl hkl') :=
  LinearEquiv.ofBijective _ (bijective_hodgeLaplacianKer o hkl hkl')

/-- The projection `φ ↦ φ - H φ` onto the forms with zero harmonic projection. -/
private def subHarmonicProjection :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      LinearMap.ker (harmonicProjection o hkl hkl') :=
  LinearMap.codRestrict _ (LinearMap.id - (harmonicForms o hkl').subtype ∘ₗ
    harmonicProjection o hkl hkl') fun φ ↦ LinearMap.mem_ker.2 (by simp)

/-- **The Green operator** of the Hodge Laplacian on smooth `(k + 1)`-forms of a compact oriented
Riemannian manifold without boundary, in an intermediate degree: `G φ` is the unique smooth form
with zero harmonic projection and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperator_eq_iff`). -/
def greenOperator :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) :=
  (LinearMap.ker (harmonicProjection o hkl hkl')).subtype ∘ₗ
    (hodgeLaplacianKerEquiv o hkl hkl').symm.toLinearMap ∘ₗ subHarmonicProjection o hkl hkl'

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G φ) = φ - H φ`. -/
theorem hodgeLaplacian_greenOperator (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hkl' (greenOperator o hkl hkl' φ) =
      φ - harmonicProjection o hkl hkl' φ :=
  congrArg Subtype.val ((hodgeLaplacianKerEquiv o hkl hkl').apply_symm_apply
    (subHarmonicProjection o hkl hkl' φ))

/-- **The Green operator takes values orthogonal to the harmonic forms**: `H (G φ) = 0`. -/
@[simp]
theorem harmonicProjection_greenOperator (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjection o hkl hkl' (greenOperator o hkl hkl' φ) = 0 :=
  LinearMap.mem_ker.1 (Submodule.coe_mem _)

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
        SmoothForm.hodgeLaplacian o hkl' β = φ - harmonicProjection o hkl hkl' φ := by
  refine ⟨?_, fun ⟨hH, hΔ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨harmonicProjection_greenOperator o hkl hkl' φ, hodgeLaplacian_greenOperator o hkl hkl' φ⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjection_eq_zero o hkl hkl' ?_ ?_
    · rw [map_sub, hodgeLaplacian_greenOperator, hΔ, sub_self]
    · let : AddCommGroup (harmonicForms o hkl') := Submodule.addCommGroup _
      rw [LinearMap.map_sub, harmonicProjection_greenOperator, hH, sub_self]

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic forms**:
`G (Δ β) = β - H β`. -/
theorem greenOperator_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperator o hkl hkl' (SmoothForm.hodgeLaplacian o hkl' β) =
      β - harmonicProjection o hkl hkl' β := by
  refine (greenOperator_eq_iff o hkl hkl').2
    ⟨harmonicProjection_sub_harmonicProjection o hkl hkl' β, ?_⟩
  have hH : SmoothForm.hodgeLaplacian o hkl' (harmonicProjection o hkl hkl' β) = 0 :=
    (mem_harmonicForms o hkl' _).1 (Submodule.coe_mem _)
  rw [map_sub, hH, sub_zero, harmonicProjection_hodgeLaplacian, Submodule.coe_zero, sub_zero]

/-- **The Green operator vanishes exactly on the harmonic forms.** -/
theorem greenOperator_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperator o hkl hkl' φ = 0 ↔ φ ∈ harmonicForms o hkl' := by
  rw [greenOperator_eq_iff, map_zero, map_zero]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hφ ↦ ⟨rfl, ?_⟩⟩
  · rw [eq_comm, sub_eq_zero] at h
    exact h ▸ Submodule.coe_mem _
  · have h : (harmonicProjection o hkl hkl' φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) =
        φ := by
      simpa using congrArg Subtype.val (harmonicProjection_coe o hkl hkl' ⟨φ, hφ⟩)
    rw [h, sub_self]

/-- The Green operator kills harmonic forms. -/
@[simp]
theorem greenOperator_coe (α : harmonicForms o hkl') :
    greenOperator o hkl hkl' (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 :=
  (greenOperator_eq_zero_iff o hkl hkl').2 α.property

/-- The kernel of the Green operator is the space of harmonic forms. -/
theorem ker_greenOperator : LinearMap.ker (greenOperator o hkl hkl') = harmonicForms o hkl' :=
  Submodule.ext fun _ ↦ greenOperator_eq_zero_iff o hkl hkl'

/-- The range of the Green operator is the kernel of the harmonic projection, the forms
orthogonal to all harmonic forms. -/
theorem range_greenOperator :
    LinearMap.range (greenOperator o hkl hkl') = LinearMap.ker (harmonicProjection o hkl hkl') := by
  refine le_antisymm ?_ fun β hβ ↦ ⟨SmoothForm.hodgeLaplacian o hkl' β, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact harmonicProjection_greenOperator o hkl hkl' φ
  · rw [greenOperator_hodgeLaplacian, LinearMap.mem_ker.1 hβ, Submodule.coe_zero, sub_zero]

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
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hkl₂' hkl', hodgeLaplacian_greenOperator, map_sub, hH,
    harmonicProjection_mextDerivₗ, Submodule.coe_zero, sub_zero]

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
  rw [SmoothForm.hodgeLaplacian_codifferential o hkl hkl', hodgeLaplacian_greenOperator, map_sub,
    hH, harmonicProjection_codifferential, Submodule.coe_zero, sub_zero]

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
  (mem_coexactForms_add_one o hkl'' _).2 ⟨_, rfl⟩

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

/-- **Uniqueness of the coexact primitive**: a coexact primitive of an exact form `η` is `S η`. -/
theorem primitiveSelector_eq_of_mem_coexactForms (hkl'' : k + (l + 1 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k} (hβ : β ∈ coexactForms o hkl'')
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hη : η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1))
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k β = η) :
    primitiveSelector o hkl hkl' η = β := by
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

end TauCeti
