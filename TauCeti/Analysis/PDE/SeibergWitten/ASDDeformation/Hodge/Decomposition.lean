/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.SelfDual.Basic

/-!
# The Hodge decomposition of the anti-self-dual deformation operator

Let `M` be a closed oriented Riemannian four-manifold, modelled on `ℝⁿ`. Taubes's normalized
deformation operator `δ₀ a = (-d*a, √2 (da)⁺)` (`TauCeti.SeibergWitten.asdDeformationOperator`)
maps one-forms to pairs of a function and a self-dual two-form, and its formal adjoint is
`δ₀*(f, γ) = -df + √2 d*γ` (`TauCeti.SeibergWitten.asdDeformationFormalAdjoint`). This file proves
the Hodge decomposition of `δ₀` on smooth forms:

`Ω⁰(M) × Ω⁺(M) = δ₀ Ω¹(M) ⊕ ker δ₀*`

(`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_ker_asdDeformationFormalAdjoint`),
and identifies `ker δ₀*` with the harmonic functions and the harmonic self-dual two-forms, the
harmonic representatives of `H⁰ ⊕ H⁺`
(`TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms`). So these harmonic
forms complement the range of `δ₀`
(`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`), which is the
complement through which the determinant line of `δ₀` is compared with the harmonic model and the
homology orientation (`TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv`).
The kernel of `δ₀`, the harmonic one-forms, and the kernel of `δ₀*` are finite-dimensional
(`TauCeti.SeibergWitten.finiteDimensional_ker_asdDeformationOperator`,
`TauCeti.SeibergWitten.finiteDimensional_ker_asdDeformationFormalAdjoint`).

**Independence.** If `δ₀ a` lies in `ker δ₀*`, then `Δa = δ₀* δ₀ a = 0`
(`TauCeti.SeibergWitten.asdDeformationFormalAdjoint_comp_asdDeformationOperator`), so `a` is closed
and coclosed and `δ₀ a = 0` (`TauCeti.SeibergWitten.ker_asdDeformationOperator`).

**Spanning.** Let `(f, γ)` be a function and a self-dual form.

* By the Hodge decomposition of functions, `f = h₀ + d*b` with `h₀` harmonic
  (`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`), so `(f, γ) - δ₀(-b) = (h₀, γ')` for a
  self-dual form `γ'`.
* By the Poisson equation for self-dual forms, `γ' = h⁺ + Δβ` with `β` self-dual and `h⁺` harmonic
  (`TauCeti.exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms`), and
  `δ₀ δ₀*(0, β) = (0, Δβ)`
  (`TauCeti.SeibergWitten.asdDeformationOperator_comp_asdDeformationFormalAdjoint`).

Hence `(f, γ) = δ₀(-b + δ₀*(0, β)) + (h₀, h⁺)`, and `(h₀, h⁺)` is closed, so it lies in `ker δ₀*`.

## Main results

* `TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_ker_asdDeformationFormalAdjoint`:
  `Ω⁰ × Ω⁺ = δ₀ Ω¹ ⊕ ker δ₀*`.
* `TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms`: `ker δ₀*` is the
  product of the harmonic functions and the harmonic self-dual two-forms.
* `TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`: these harmonic
  forms complement the range of `δ₀`.
* `TauCeti.SeibergWitten.finiteDimensional_ker_asdDeformationOperator`,
  `TauCeti.SeibergWitten.finiteDimensional_ker_asdDeformationFormalAdjoint`,
  `TauCeti.SeibergWitten.finiteDimensional_quotient_range_asdDeformationOperator`: the kernels of
  `δ₀` and `δ₀*` and the cokernel of `δ₀` are finite-dimensional.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §4.2.1: the cohomology of the abelian deformation complex is `H¹ ⊕ H⁰ ⊕ H⁺`.
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the normalized deformation operator and the canonical homology orientation.
-/

public section

noncomputable section

open Bundle LinearMap
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

/-- **The Hodge decomposition of `δ₀`.** On a closed oriented Riemannian four-manifold, the pairs
of a smooth function and a smooth self-dual two-form are the direct sum of the range of
`δ₀ = (-d*, √2 d⁺)` and the kernel of its formal adjoint `δ₀* = -d + √2 d*`. -/
theorem isCompl_range_asdDeformationOperator_ker_asdDeformationFormalAdjoint :
    IsCompl (range (asdDeformationOperator o)) (ker (asdDeformationFormalAdjoint o)) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun p _ ↦ ?_)⟩
  · -- `δ₀* δ₀ a = Δa = 0` makes `a` harmonic, hence closed and coclosed, so `δ₀ a = 0`.
    rintro _ ⟨a, rfl⟩ ha
    have hΔ := (mem_harmonicForms_add_one_iff o (k := 0) (l := 3) rfl a).1 <|
      (mem_harmonicForms o _ a).2 <| by
        rw [← asdDeformationFormalAdjoint_comp_asdDeformationOperator, comp_apply]
        exact mem_ker.1 ha
    exact mem_ker.1 ((ker_asdDeformationOperator o).ge ⟨hΔ.1, hΔ.2⟩)
  obtain ⟨f, γ⟩ := p
  -- Split `f = h₀ + d*b` with `h₀` harmonic.
  obtain ⟨h₀, hh₀, c, hc, rfl⟩ := Submodule.mem_sup.1 <|
    (harmonicForms_sup_coexactForms_eq_top_zero o (l := 3) rfl).ge (Submodule.mem_top (x := f))
  obtain ⟨b, rfl⟩ := (mem_coexactForms_add_one o (show 0 + (3 + 1) = 2 + 2 from rfl) c).1 hc
  -- Split the remaining self-dual form `γ' = γ - (δ₀ (-b)).2` as `h⁺ + Δβ`.
  set γ' := γ - (asdDeformationOperator o (-b)).2
  obtain ⟨β, hβ, hh⟩ := exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms o γ'.property
  set hplus : SmoothForm.selfDualForms o := γ' - SmoothForm.selfDualHodgeLaplacian o ⟨β, hβ⟩
  have hδ : asdDeformationOperator o (asdDeformationFormalAdjoint o (0, ⟨β, hβ⟩)) =
      (0, SmoothForm.selfDualHodgeLaplacian o ⟨β, hβ⟩) := by
    rw [← comp_apply, asdDeformationOperator_comp_asdDeformationFormalAdjoint, prodMap_apply,
      map_zero]
  have hdecomp : ((h₀ + SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) b, γ) :
        SmoothForm _ M ℝ 0 × SmoothForm.selfDualForms o) =
      asdDeformationOperator o (-b + asdDeformationFormalAdjoint o (0, ⟨β, hβ⟩)) + (h₀, hplus) := by
    rw [map_add, hδ]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg, map_neg, asdDeformationOperator_apply_fst, neg_neg,
        add_zero]
      exact add_comm _ _
    · simp only [Prod.snd_add, hplus, γ']
      abel
  rw [hdecomp]
  refine add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
  -- `(h₀, h⁺)` is closed, so `δ₀*` annihilates it.
  refine mem_ker.2 ((asdDeformationFormalAdjoint_eq_zero_iff o _).2 ⟨?_, ?_⟩)
  · exact (mem_harmonicForms_zero_iff o _ h₀).1 hh₀
  · exact (mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms o hplus.property).1
      (by simpa [hplus] using hh)

/-- **The kernel of `δ₀*` is the harmonic model of `H⁰ ⊕ H⁺`.** On a closed oriented Riemannian
four-manifold, `δ₀* = -d + √2 d*` vanishes exactly on the pairs of a harmonic function and a
harmonic self-dual two-form. -/
theorem ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms :
    ker (asdDeformationFormalAdjoint o) =
      (harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  ext p
  rw [mem_ker, asdDeformationFormalAdjoint_eq_zero_iff, Submodule.mem_prod, Submodule.mem_comap,
    Submodule.subtype_apply, mem_harmonicForms_zero_iff,
    mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms o p.2.property]

/-- **The harmonic forms complement the range of `δ₀`.** On a closed oriented Riemannian
four-manifold, the harmonic functions and the harmonic self-dual two-forms, the harmonic
representatives of `H⁰ ⊕ H⁺`, are a complement of the range of `δ₀ = (-d*, √2 d⁺)`. This is the
complementarity hypothesis of
`TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv` and
`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`. -/
theorem isCompl_range_asdDeformationOperator_prod_harmonicForms :
    IsCompl (range (asdDeformationOperator o))
      ((harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype)) :=
  ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms o ▸
    isCompl_range_asdDeformationOperator_ker_asdDeformationFormalAdjoint o

/-- **The kernel of `δ₀` is finite-dimensional.** On a closed oriented Riemannian four-manifold, the
kernel of `δ₀ = (-d*, √2 d⁺)` consists of the harmonic one-forms, a finite-dimensional space. -/
theorem finiteDimensional_ker_asdDeformationOperator :
    FiniteDimensional ℝ (ker (asdDeformationOperator o)) := by
  have := finiteDimensional_harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl)
  refine Submodule.finiteDimensional_of_le
    (S₂ := harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl)) fun a ha ↦ ?_
  rw [ker_asdDeformationOperator] at ha
  exact (mem_harmonicForms_add_one_iff o (k := 0) (l := 3) rfl a).2 ha

/-- **The kernel of `δ₀*` is finite-dimensional.** On a closed oriented Riemannian four-manifold,
the kernel of `δ₀* = -d + √2 d*`, which complements the range of `δ₀`, is finite-dimensional: it is
the product of the harmonic functions and the harmonic self-dual two-forms. -/
theorem finiteDimensional_ker_asdDeformationFormalAdjoint :
    FiniteDimensional ℝ (ker (asdDeformationFormalAdjoint o)) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  rw [ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms]
  exact Module.Finite.equiv (Submodule.prodEquiv _ _).symm

/-- **The cokernel of `δ₀` is finite-dimensional.** On a closed oriented Riemannian four-manifold,
the kernel of `δ₀*`, a finite-dimensional space, complements the range of `δ₀ = (-d*, √2 d⁺)`. -/
theorem finiteDimensional_quotient_range_asdDeformationOperator :
    FiniteDimensional ℝ ((SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ⧸
      range (asdDeformationOperator o)) :=
  have := finiteDimensional_ker_asdDeformationFormalAdjoint o
  Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_asdDeformationOperator_ker_asdDeformationFormalAdjoint o)).symm

end TauCeti.SeibergWitten
