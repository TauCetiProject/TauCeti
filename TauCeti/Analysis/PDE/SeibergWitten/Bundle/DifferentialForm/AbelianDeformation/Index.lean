/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.Comparison

/-!
# The index of the abelian deformation operator of a `Spinᶜ` structure

Let `M` be a Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, and suppose that the
orientation of `M` is the one induced by `s`. The abelian deformation operator of `s`,
`T θ = (2 div θ♯, d⁺θ)` (`TauCeti.SpinCStructure.abelianDeformationSection`), takes its self-dual
part in the associated bundle `Λ⁺_s`, whereas the operator `T a = (-2 d*a, (da)⁺)` of the oriented
manifold (`TauCeti.SeibergWitten.abelianDeformationOperator`) takes it in the smooth self-dual
two-forms `Ω⁺(M)`. The two operators agree when smooth forms are read as sections
(`TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`). So on a closed manifold
`T_s` has the index of `T` on smooth forms, `b₁ - b₀ - b₂⁺`
(`TauCeti.SpinCStructure.index_abelianDeformationSection`), which is `b₁ - 1 - b₂⁺` when the
manifold is connected (`TauCeti.SpinCStructure.index_abelianDeformationSection_of_connectedSpace`).
More precisely `dim ker T_s = b₁` and `dim coker T_s = b₀ + b₂⁺`; these two dimensions enter the
sign by which charge conjugation acts on the determinant line of the linearized Seiberg–Witten
equations.

## Main results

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

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-! ### The comparison as an equation of linear maps -/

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

/-- `abelianDeformationSection_toContMDiffSection` as an equation of linear maps: the operator of
`s` is that of the oriented manifold transported along isomorphisms of the domains and of the
targets. -/
private theorem abelianDeformationSection_eq_arrowCongr [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    s.abelianDeformationSection o hQ b hs =
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).arrowCongr
        (s.deformationTargetEquivSection o hQ b hs hso)
        (SeibergWitten.abelianDeformationOperator om) := by
  refine LinearMap.ext fun θ ↦ ?_
  obtain ⟨θ, rfl⟩ := (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).surjective θ
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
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
  rw [abelianDeformationSection_eq_arrowCongr hs hso, LinearMap.index_arrowCongr,
    SeibergWitten.index_abelianDeformationOperator]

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
  rw [abelianDeformationSection_eq_arrowCongr hs hso, LinearEquiv.ker_arrowCongr,
    LinearEquiv.finrank_map_eq, SeibergWitten.finrank_ker_abelianDeformationOperator]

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
  rw [abelianDeformationSection_eq_arrowCongr hs hso, LinearMap.finrank_quotient_range_arrowCongr,
    SeibergWitten.finrank_quotient_range_abelianDeformationOperator]

end Index

end TauCeti.SpinCStructure
