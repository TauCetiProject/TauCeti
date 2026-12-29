/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# The index of the abelian deformation operator of a `Spinᶜ` structure

Let `M` be a Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, and suppose that the
orientation of `M` is the one induced by `s`. The abelian deformation operator of `s`,
`T θ = (2 div θ♯, d⁺θ)` (`TauCeti.SpinCStructure.abelianDeformationSection`), takes its self-dual
part in the associated bundle `Λ⁺_s`, whereas the operator `T a = (-2 d*a, (da)⁺)` of the oriented
manifold (`TauCeti.SeibergWitten.abelianDeformationOperator`) takes it in the smooth self-dual
two-forms `Ω⁺(M)`. This file identifies the two.

With the identification of smooth zero-forms and smooth functions
(`TauCeti.SmoothBundleForm.degreeZeroEquiv`) and that of self-dual two-forms with sections of
`Λ⁺_s` (`TauCeti.SpinCStructure.selfDualFormsEquivSection`), the two operators agree:
`T_s` read on smooth forms is `T` followed by these equivalences
(`TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`). The function components
agree because `d* = -div` on one-forms
(`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`), and the self-dual
components because the self-dual part in `Λ⁺_s` of `dθ` only sees its self-dual part `(dθ)⁺`
(`TauCeti.SpinCStructure.selfDualPartForm_selfDualProjCLM`). So on a closed manifold `T_s` has the
index of `T` on smooth forms, `b₁ - b₀ - b₂⁺`
(`TauCeti.SpinCStructure.index_abelianDeformationSection`), which is `b₁ - 1 - b₂⁺` when the
manifold is connected (`TauCeti.SpinCStructure.index_abelianDeformationSection_of_connectedSpace`).
More precisely `dim ker T_s = b₁` and `dim coker T_s = b₀ + b₂⁺`; these two dimensions enter the
sign by which charge conjugation acts on the determinant line of the linearized Seiberg–Witten
equations.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`: `T_s` is `T` read through
  these identifications.
* `TauCeti.SpinCStructure.index_abelianDeformationSection`: the index of `T_s` on smooth sections
  is `b₁ - b₀ - b₂⁺`.
* `TauCeti.SpinCStructure.index_abelianDeformationSection_of_connectedSpace`: on a connected
  manifold, the index of `T_s` is `b₁ - 1 - b₂⁺`.
* `TauCeti.SpinCStructure.finrank_ker_abelianDeformationSection`: `dim ker T_s = b₁`.
* `TauCeti.SpinCStructure.finrank_quotient_range_abelianDeformationSection`:
  `dim coker T_s = b₀ + b₂⁺`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.Manifold (divergence)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_abelianDeformationIndexModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

local notation "Λ⁺" => selfDual o hQ b

/-! ### The comparison of the operators -/

section Comparison

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation I M (Fin (2 + 2))}

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- **The abelian deformation operator of `s` is that of the oriented manifold**: when `s` induces
the orientation of `M`, the operator `T_s θ = (2 div θ♯, d⁺θ)` at a smooth one-form `θ` is the pair
of sections given by the function `-2 d*θ` and the self-dual form `(dθ)⁺`, the components of
`T θ` (`TauCeti.SeibergWitten.abelianDeformationOperator`), the latter read in `Λ⁺_s` by
`TauCeti.SpinCStructure.selfDualFormsEquivSection`. -/
theorem abelianDeformationSection_toContMDiffSection [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) (θ : SmoothForm I M ℝ 1) :
    s.abelianDeformationSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) =
      (ContMDiffSection.prodLinearEquiv ℝ I _ _ ∞ _ _).symm
        (SmoothBundleForm.degreeZeroEquiv (SeibergWitten.abelianDeformationOperator om θ).1,
          s.selfDualFormsEquivSection o hQ b hs hso
            (SeibergWitten.abelianDeformationOperator om θ).2) := by
  have hθ : ⇑(SmoothBundleForm.toContMDiffSection θ) = θ.val :=
    funext (SmoothBundleForm.toContMDiffSection_apply θ)
  ext x : 1
  refine Prod.ext ?_ ?_
  · -- The function components: `d* = -div` on one-forms.
    have h := SmoothForm.codifferential_apply_eq_neg_divergence_metricDual om
      (show 0 + 1 + 3 = 2 + 2 from rfl) θ x
    rw [show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _] at h
    simp [h]
  · -- The self-dual components: the self-dual part in `Λ⁺_s` of `dθ` is that of `(dθ)⁺`.
    simp [hθ, selfDualDerivSection_apply, RoughForm.selfDualPart_eq_selfDualProjCLM,
      selfDualPartForm_selfDualProjCLM (hso x)]

/-- The pairs of a smooth function and a smooth self-dual two-form of `M`, as smooth sections of
`ℝ ⊕ Λ⁺_s`. -/
private def abelianDeformationTargetEquiv [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) ≃ₗ[ℝ]
      Cₛ^∞⟮I; ℝ × Λ⁺, Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ :=
  (SmoothBundleForm.degreeZeroEquiv.prodCongr (s.selfDualFormsEquivSection o hQ b hs hso)).trans
    (ContMDiffSection.prodLinearEquiv ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ)
      (s.selfDualTwoFormBundle o hQ b)).symm

/-- `abelianDeformationSection_toContMDiffSection` as an equation of linear maps: the operator of
`s` is that of the oriented manifold between isomorphisms of the domains and of the targets. -/
private theorem abelianDeformationSection_eq_comp [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    s.abelianDeformationSection o hQ b hs =
      (abelianDeformationTargetEquiv (o := o) (hQ := hQ) (b := b) hs hso).toLinearMap ∘ₗ
        SeibergWitten.abelianDeformationOperator om ∘ₗ
          (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap := by
  refine LinearMap.ext fun θ ↦ ?_
  obtain ⟨θ, rfl⟩ := (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).surjective θ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_apply]
  exact abelianDeformationSection_toContMDiffSection hs hso θ

end Comparison

/-! ### The index -/

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2))}

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- **The index of the abelian deformation operator of `s` is `b₁ - b₀ - b₂⁺`.** On a closed
Riemannian four-manifold oriented by a smooth `Spinᶜ` structure `s`, the operator
`T_s θ = (2 div θ♯, d⁺θ)` on smooth sections has index `dim ker - dim coker` equal to the first
Betti number minus the zeroth minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_abelianDeformationSection (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (s.abelianDeformationSection o hQ b hs).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) := by
  rw [abelianDeformationSection_eq_comp hs hso, LinearMap.index_equiv_comp,
    LinearMap.index_comp_equiv, SeibergWitten.index_abelianDeformationOperator]

/-- **The index of the abelian deformation operator of `s` on a connected manifold is
`b₁ - 1 - b₂⁺`.** On a closed connected Riemannian four-manifold oriented by a smooth `Spinᶜ`
structure `s`, the operator `T_s θ = (2 div θ♯, d⁺θ)` on smooth sections has index the first Betti
number minus one minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_abelianDeformationSection_of_connectedSpace [ConnectedSpace M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (s.abelianDeformationSection o hQ b hs).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) - 1 -
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) := by
  rw [index_abelianDeformationSection hs hso, finrank_deRhamCohomology_zero, Nat.cast_one]

/-- **The kernel of the abelian deformation operator has dimension `b₁`.** On a closed Riemannian
four-manifold oriented by a smooth `Spinᶜ` structure `s`, the kernel of `T_s θ = (2 div θ♯, d⁺θ)`
on smooth sections has the dimension of the first de Rham cohomology. -/
theorem finrank_ker_abelianDeformationSection (hso : ∀ x, o[s, x] = om.orientationAt x) :
    finrank ℝ (LinearMap.ker (s.abelianDeformationSection o hQ b hs)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [abelianDeformationSection_eq_comp hs hso, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    SeibergWitten.finrank_ker_abelianDeformationOperator]

/-- **The cokernel of the abelian deformation operator has dimension `b₀ + b₂⁺`.** On a closed
Riemannian four-manifold oriented by a smooth `Spinᶜ` structure `s`, the cokernel of
`T_s θ = (2 div θ♯, d⁺θ)` on smooth sections has the dimension of the zeroth de Rham cohomology plus
that of the space of harmonic self-dual two-forms. -/
theorem finrank_quotient_range_abelianDeformationSection
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ × Λ⁺,
        Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ ⧸
          LinearMap.range (s.abelianDeformationSection o hQ b hs)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) := by
  rw [← SeibergWitten.finrank_quotient_range_abelianDeformationOperator om]
  refine (Submodule.Quotient.equiv _ _
    (abelianDeformationTargetEquiv (o := o) (hQ := hQ) (b := b) hs hso) ?_).finrank_eq.symm
  rw [abelianDeformationSection_eq_comp hs hso, ← LinearMap.range_comp, ← LinearMap.comp_assoc,
    LinearEquiv.range_comp]

end Index

end TauCeti.SpinCStructure
