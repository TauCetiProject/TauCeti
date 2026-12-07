/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem

/-!
# The index of the abelian deformation operator

Let `M` be a closed oriented Riemannian four-manifold, modelled on `ℝⁿ`. The abelian deformation
operator `T a = (-2 d*a, (da)⁺)` of the Seiberg–Witten equations
(`TauCeti.SeibergWitten.abelianDeformationOperator`) and Taubes's normalized form
`δ₀ a = (-d*a, √2 (da)⁺)` (`TauCeti.SeibergWitten.asdDeformationOperator`) map smooth one-forms to
pairs of a smooth function and a smooth self-dual two-form. This file computes the dimensions of
their kernels and cokernels on smooth forms, and hence their indices, in terms of the Betti numbers
`b₀ = dim H⁰(M)`, `b₁ = dim H¹(M)` of de Rham cohomology and `b₂⁺`, the dimension of the space of
harmonic self-dual two-forms:

* the kernel of `δ₀` is the space of harmonic one-forms
  (`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`), of dimension `b₁` by the
  Hodge theorem (`TauCeti.SeibergWitten.finrank_ker_asdDeformationOperator`);
* the cokernel of `δ₀` is isomorphic to the complement `ker δ₀*` of its range, the harmonic
  functions and the harmonic self-dual two-forms
  (`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`), so it has
  dimension `b₀ + b₂⁺` (`TauCeti.SeibergWitten.finrank_quotient_range_asdDeformationOperator`);
* the index of `δ₀` is therefore `b₁ - b₀ - b₂⁺`
  (`TauCeti.SeibergWitten.index_asdDeformationOperator`).

Since `T = R ∘ δ₀` for the invertible rescaling `R (g, η) = (2 g, (√2 / 2) η)` of the target
(`TauCeti.SeibergWitten.deformationTargetRescale_comp_asdDeformationOperator`), the same holds for
`T` (`TauCeti.SeibergWitten.finrank_ker_abelianDeformationOperator`,
`TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationOperator`,
`TauCeti.SeibergWitten.index_abelianDeformationOperator`). On a connected manifold `b₀ = 1`, the
cokernel of `T` has dimension `1 + b₂⁺` and its index is `b₁ - 1 - b₂⁺`
(`TauCeti.SeibergWitten.index_abelianDeformationOperator_of_connectedSpace`), the index that enters
the expected dimension of the Seiberg–Witten moduli space and the sign of charge conjugation.

Every operator `L : Ω¹ → Ω⁰ × Ω⁺` has the same index read on smooth sections of the bundles
`Λ¹ T*M` and `Λ⁰ T*M ⊕ Λ⁺` (`TauCeti.SeibergWitten.index_deformationOperatorSection`), so
`δ₀` on sections, whose index is that of every operator of the homotopy to Taubes's complex-linear
operator, has index `b₁ - b₀ - b₂⁺` (`TauCeti.SeibergWitten.index_asdDeformationSection`).

## Main results

* `TauCeti.SeibergWitten.finrank_ker_asdDeformationOperator`,
  `TauCeti.SeibergWitten.finrank_quotient_range_asdDeformationOperator`,
  `TauCeti.SeibergWitten.index_asdDeformationOperator`: `dim ker δ₀ = b₁`,
  `dim coker δ₀ = b₀ + b₂⁺` and `ind δ₀ = b₁ - b₀ - b₂⁺`.
* `TauCeti.SeibergWitten.finrank_ker_abelianDeformationOperator`,
  `TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationOperator`,
  `TauCeti.SeibergWitten.index_abelianDeformationOperator`: the same for `T`.
* `TauCeti.SeibergWitten.index_abelianDeformationOperator_of_connectedSpace`:
  `ind T = b₁ - 1 - b₂⁺` on a connected manifold.
* `TauCeti.SeibergWitten.index_asdDeformationSection`: the index of `δ₀` on sections.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §2: the index
  `b₁ - 1 - b₂⁺` of the abelian deformation operator.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §4.2.1: the cohomology of the abelian deformation complex is `H¹ ⊕ H⁰ ⊕ H⁺`.
-/

public section

noncomputable section

open Bundle LinearMap Module
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

/-! ### Operators on smooth forms and on sections -/

section Section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

/-- An operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` read on smooth sections of `Λ¹ T*M` and
`Λ⁰ T*M ⊕ Λ⁺` has the index of `L`: the two are identified by linear isomorphisms of their domains
and targets. -/
@[simp]
theorem index_deformationOperatorSection
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationOperatorSection o L).index = L.index := by
  have h : deformationOperatorSection o L = (deformationTargetSectionEquiv o).toLinearMap ∘ₗ L ∘ₗ
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap :=
    LinearMap.ext fun s ↦ by simp
  rw [h, index_equiv_comp, index_comp_equiv]

end Section

/-! ### The index on a closed four-manifold -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

/-- **The kernel of `δ₀` is the space of harmonic one-forms.** On a closed oriented Riemannian
four-manifold, `δ₀ = (-d*, √2 d⁺)` vanishes exactly on the closed and coclosed one-forms. -/
theorem ker_asdDeformationOperator_eq_harmonicForms :
    ker (asdDeformationOperator o) = harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl) := by
  ext a
  rw [ker_asdDeformationOperator, Submodule.mem_inf, mem_ker, mem_ker,
    mem_harmonicForms_add_one_iff o (k := 0) (l := 3) rfl a]

/-- **The kernel of `δ₀` has dimension `b₁`.** On a closed oriented Riemannian four-manifold, the
kernel of `δ₀ = (-d*, √2 d⁺)` on smooth one-forms has the dimension of the first de Rham
cohomology. -/
theorem finrank_ker_asdDeformationOperator :
    finrank ℝ (ker (asdDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [ker_asdDeformationOperator_eq_harmonicForms]
  exact (harmonicFormsEquivDeRhamCohomology o _).finrank_eq

/-- **The cokernel of `δ₀` has dimension `b₀ + b₂⁺`.** On a closed oriented Riemannian
four-manifold, the cokernel of `δ₀ = (-d*, √2 d⁺)` on smooth forms has the dimension of the
zeroth de Rham cohomology plus that of the space of harmonic self-dual two-forms. -/
theorem finrank_quotient_range_asdDeformationOperator :
    finrank ℝ ((SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ⧸
        range (asdDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  -- The cokernel is the complement of the range, the harmonic functions and self-dual forms.
  rw [(Submodule.quotientEquivOfIsCompl _ _
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o)).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (harmonicFormsEquivDeRhamCohomology o _).finrank_eq]

/-- **The index of `δ₀` is `b₁ - b₀ - b₂⁺`.** On a closed oriented Riemannian four-manifold, the
index `dim ker - dim coker` of `δ₀ = (-d*, √2 d⁺)` on smooth forms is the first Betti number minus
the zeroth Betti number minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_asdDeformationOperator :
    (asdDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [index_eq_finrank_sub, finrank_ker_asdDeformationOperator,
    finrank_quotient_range_asdDeformationOperator]
  push_cast
  ring

/-- **The kernel of `T` has dimension `b₁`.** On a closed oriented Riemannian four-manifold, the
kernel of the abelian deformation operator `T = (-2 d*, d⁺)` on smooth one-forms has the dimension
of the first de Rham cohomology. -/
theorem finrank_ker_abelianDeformationOperator :
    finrank ℝ (ker (abelianDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [ker_abelianDeformationOperator_eq_ker_asdDeformationOperator,
    finrank_ker_asdDeformationOperator]

/-- **The cokernel of `T` has dimension `b₀ + b₂⁺`.** On a closed oriented Riemannian
four-manifold, the cokernel of the abelian deformation operator `T = (-2 d*, d⁺)` on smooth forms
has the dimension of the zeroth de Rham cohomology plus that of the space of harmonic self-dual
two-forms. -/
theorem finrank_quotient_range_abelianDeformationOperator :
    finrank ℝ ((SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ⧸
        range (abelianDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  -- The rescaling of the target carries the range of `δ₀` onto the range of `T`.
  rw [range_abelianDeformationOperator_eq_map_range_asdDeformationOperator,
    ← (Submodule.Quotient.equiv _ _ (deformationTargetRescale o) rfl).finrank_eq,
    finrank_quotient_range_asdDeformationOperator]

/-- **The index of `T` is `b₁ - b₀ - b₂⁺`.** On a closed oriented Riemannian four-manifold, the
index `dim ker - dim coker` of the abelian deformation operator `T = (-2 d*, d⁺)` on smooth forms
is that of `δ₀`. -/
theorem index_abelianDeformationOperator :
    (abelianDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, index_equiv_comp,
    index_asdDeformationOperator]

/-- **The index of `T` on a connected manifold is `b₁ - 1 - b₂⁺`.** On a closed connected oriented
Riemannian four-manifold, the abelian deformation operator `T = (-2 d*, d⁺)` has index
`b₁ - 1 - b₂⁺`, where `b₂⁺` is the dimension of the space of harmonic self-dual two-forms. -/
theorem index_abelianDeformationOperator_of_connectedSpace [ConnectedSpace M] :
    (abelianDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) - 1 -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [index_abelianDeformationOperator, finrank_deRhamCohomology_zero, Nat.cast_one]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo in
/-- **The index of `δ₀` on sections is `b₁ - b₀ - b₂⁺`.** On a closed oriented Riemannian
four-manifold, `δ₀ : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)` has index `b₁ - b₀ - b₂⁺`. -/
theorem index_asdDeformationSection :
    (asdDeformationSection o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have h : asdDeformationSection o = deformationOperatorSection o (asdDeformationOperator o) :=
    LinearMap.ext fun s ↦ by simp
  rw [h, index_deformationOperatorSection, index_asdDeformationOperator]

end TauCeti.SeibergWitten
