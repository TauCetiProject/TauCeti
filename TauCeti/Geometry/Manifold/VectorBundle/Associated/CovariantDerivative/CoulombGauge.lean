/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Coulomb.Gauge

/-!
# Weakly flat connections in Coulomb gauge are smooth

Let `P` be a smooth principal `G`-bundle over a compact Riemannian manifold `M` of dimension `n`,
modelled on `ℝⁿ`, and let `Θ` be a smooth connection form on `P`. A connection of class `H^s` on `P`
is `Θ + a` for an `ad(P)`-valued one-form `a` of class `H^s`. When `s > n / 2` the quadratic term of
its curvature

`F_{Θ + a} = F_Θ + d_Θ a + ½ [a ∧ a]`

is defined by the multiplication of Sobolev sections, and the curvature is of class `H^t` for all
`t ≤ s - 1`. This file proves that if `Θ + a` is weakly flat and in Coulomb gauge relative to `Θ`,

`F_Θ + d_Θ a + ½ [a ∧ a] = 0`,  `d_Θ^* a = 0`,

then `a` is smooth, and `Θ + a` is a smooth flat connection. The Coulomb condition cannot be
dropped: a gauge transformation of low regularity takes a smooth flat connection to a weakly flat
one which need not be smooth.

The proof reads the two equations on the base, where `d_Θ` is the exterior covariant derivative of
the connection induced on `ad(P)`
(`TauCeti.AssociatedBundle.exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms`), and
applies the regularity theorem for one-forms in Coulomb gauge with values in a general vector bundle
(`CovariantDerivative.exists_ofContMDiffSection_eq_of_sobolevCurvature_eq`).

## Main definitions

* `TauCeti.AssociatedBundle.sobolevCurvature`: the curvature of the connection `Θ + a` of
  class `H^s`.

## Main results

* `TauCeti.AssociatedBundle.sobolevCurvature_ofContMDiffSection`: for smooth `a` it is the classical
  curvature of the connection form `Θ + a`.
* `exists_ofContMDiffSection_eq_and_gaugeCurvature_add_eq_zero_of_sobolevCurvature_eq_zero`: a
  weakly flat connection of class `H^s`, `s > n / 2`, in Coulomb gauge relative to a smooth
  connection is smooth.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 and §4.2 (regularity of connections in Coulomb gauge).
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

/-- **The curvature of a connection of class `H^s`** on a principal bundle, `n / 2 < s`. For a
smooth connection form `Θ` and an `ad(P)`-valued one-form `a` of class `H^s`, this is the
`ad(P)`-valued two-form `F_Θ + d_Θ a + ½ [a ∧ a]` of class `H^t`, `t + 1 ≤ s`, which is the
curvature of `Θ + a`. On smooth `a` it is the classical curvature
(`TauCeti.AssociatedBundle.sobolevCurvature_ofContMDiffSection`). -/
def sobolevCurvature (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (a : B.sobolevSpace s) : C.sobolevSpace t :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCurvature B C
    (adTensorialFormsEquivAdjointBundleForms G P 𝓘(ℝ, CoordinateSpace n) IG 2
      (adCurvature hβ hΘ)).toContMDiffSection
    (AdjointBundle.lieSection IG G P 𝓘(ℝ, CoordinateSpace n)) hs ht a

/-- `TauCeti.AssociatedBundle.sobolevCurvature` is the curvature
`CovariantDerivative.sobolevCurvature` of `H^s` one-forms with values in `ad(P)`, for the connection
which `Θ` induces on `ad(P)`, the curvature of `Θ` and the bracket of `ad(P)`. -/
theorem sobolevCurvature_def (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevCurvature hβ hΘ B C hs ht a =
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCurvature B C
        (adTensorialFormsEquivAdjointBundleForms G P 𝓘(ℝ, CoordinateSpace n) IG 2
          (adCurvature hβ hΘ)).toContMDiffSection
        (AdjointBundle.lieSection IG G P 𝓘(ℝ, CoordinateSpace n)) hs ht a :=
  (rfl)

/-- On a smooth one-form `η`, `TauCeti.AssociatedBundle.sobolevCurvature` is the curvature of the
smooth connection form `Θ + η`. -/
theorem sobolevCurvature_ofContMDiffSection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (η : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 1) :
    sobolevCurvature hβ hΘ B C hs ht (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      C.ofContMDiffSection t (adTensorialFormsEquivAdjointBundleForms G P 𝓘(ℝ, CoordinateSpace n)
        IG 2 (adCurvature hβ
          (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))).toContMDiffSection := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [sobolevCurvature_def]
  refine CovariantDerivative.sobolevCurvature_ofContMDiffSection _ B C _ _ hs ht _ fun x u v ↦ ?_
  simp only [toContMDiffSection_apply, AdjointBundle.lieSection_apply_apply,
    adTensorialOneFormsEquivSection_apply_apply, CovariantDerivative.smoothExteriorCovDeriv_apply,
    degreeOneEquiv_symm_adTensorialOneFormsEquivSection]
  exact adTensorialFormsEquivAdjointBundleForms_adCurvature_add_apply hβ hΘ η x u v

/-- **Weakly flat connections in Coulomb gauge are smooth.** Let `P` be a principal `G`-bundle over
a compact Riemannian manifold `M` of dimension `n`, `Θ` a smooth connection form on `P` and `a` an
`ad(P)`-valued one-form of class `H^s`, `n / 2 < s`. If `Θ + a` is weakly flat,
`F_Θ + d_Θ a + ½ [a ∧ a] = 0`, and in Coulomb gauge relative to `Θ`, `d_Θ^* a = 0`, then `a` is a
smooth one-form `η` and the smooth connection form `Θ + η` is flat.

The curvature equation is imposed in `H^t` and the gauge equation in the sections of order `t`, for
any one `t ≤ s - 1`. The connection `covT` on the tangent bundle only enters the formula for the
formal adjoint `d_Θ^*`. -/
theorem exists_ofContMDiffSection_eq_and_gaugeCurvature_add_eq_zero_of_sobolevCurvature_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (covT : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _))
    [covT.ContMDiffCovariantDerivative ∞]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) {a : B.sobolevSpace s}
    (hcurv : sobolevCurvature hβ hΘ B C hs ht a = 0)
    (hgauge :
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B covT ht a = 0) :
    ∃ η : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨α, hα⟩ := CovariantDerivative.exists_ofContMDiffSection_eq_of_sobolevCurvature_eq _ A B C
    covT hs ht ((sobolevCurvature_def hβ hΘ B C hs ht a).symm.trans (hcurv.trans (map_zero _).symm))
    (hgauge.trans (map_zero _).symm)
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective α
  subst hα
  refine ⟨η, rfl, ?_⟩
  rw [sobolevCurvature_ofContMDiffSection] at hcurv
  have h₀ : (0 : SmoothBundleForm 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G)
      (AdjointBundle IG G P) 2).toContMDiffSection = 0 := by
    rw [← toContMDiffSectionEquiv_apply, LinearEquiv.map_zero]
  have h := toContMDiffSection_injective <|
    (C.ofContMDiffSection_injective t (hcurv.trans (map_zero _).symm)).trans h₀.symm
  exact (coe_adCurvature hβ _).symm.trans <| congrArg Subtype.val <|
    (LinearEquiv.map_eq_zero_iff _).1 h

end TauCeti.AssociatedBundle
