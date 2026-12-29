/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle
import TauCeti.Geometry.Symplectic.AtiyahBott.CoulombSlice

/-!
# The Atiyah–Bott form in Kuranishi's chart

Let `P` be a principal `G`-bundle over a closed oriented Riemannian surface `Σ`, with an
`Ad`-invariant inner product on the Lie algebra, and `Θ` a connection form on `P` with central
curvature. The connections `Θ + η` with `d_Θ^* η = 0` and `d_Θ^* (F_{Θ + η} - F_Θ) = 0` form
Kuranishi's thickening `𝓜` of `Θ`. Near `Θ` it is a submanifold of the connections of class `H^s`,
`s > 1`, with a chart `φ` valued in the finite-dimensional space `ℋ` of harmonic `ad(P)`-valued
one-forms (`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`).

This file computes the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` of a symmetric invariant bilinear
form `κ` in this chart: `Ω(a, b) = Ω(φ a, φ b)` for all points `a` and `b` of `𝓜`. So `Ω` on `𝓜` is
read off from its restriction to `ℋ`, which is the cup product pairing on `H¹_Θ(Σ; ad P)`
(`TauCeti.AssociatedBundle.atiyahBottForm_adHarmonicOneFormsEquiv`), and is nondegenerate if `κ` is
(`TauCeti.AssociatedBundle.nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms`).

The reason is that `φ` moves the points of `𝓜` by coexact one-forms `d_Θ^* ζ`, and these are
`Ω`-orthogonal to the coclosed one-forms and to each other
(`TauCeti.PrincipalBundle.atiyahBottForm_add_add_of_eq_smoothExteriorCodifferential`). So the
identity holds for any map which moves the points of `𝓜` by coexact forms.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_eq_of_apply_eq_add_smoothExteriorCodifferential`:
  `Ω(a, b) = Ω(φ a, φ b)` for `a` and `b` in `𝓜` and any map `φ` moving the points of `𝓜` by
  coexact forms.
* `TauCeti.PrincipalBundle.exists_openPartialHomeomorph_atiyahBottForm_eq`: there is a Kuranishi
  chart `φ` at `Θ` with `Ω(a, b) = Ω(φ a, φ b)` for `a` and `b` in `𝓜` and every `κ`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.PrincipalBundle

open AssociatedBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/- The connection which `Θ` induces on `ad(P)`. -/
local notation "∇₀" => covariantDerivative (F := AdjointModule IG G) Θ

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

omit [IsIsometricSMul G (AdjointModule IG G)] in
include hβ in
/-- **The Atiyah–Bott form along a map moving the thickening by coexact forms.** Let `Θ` be a
connection form with central curvature on a principal `G`-bundle `P` over a closed oriented
Riemannian surface, with an `Ad`-invariant inner product on the Lie algebra, and let
`φ : H^s → H^s` be any map which moves each point `α` of the thickening `𝓜` by a coexact form,
`φ α = α + d_Θ^* ζ`, such as the chart of
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`. Then
`Ω(a, b) = Ω(η, η')` for every symmetric invariant bilinear form `κ` on the Lie algebra and all
points `a` and `b` of `𝓜`, where `η` and `η'` are one-forms with `φ a = η` and `φ b = η'`. -/
theorem atiyahBottForm_eq_of_apply_eq_add_smoothExteriorCodifferential {ι : Type*} [Fintype ι]
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} {φ : B.sobolevSpace s → B.sobolevSpace s}
    (hφ : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      ∀ α ∈ (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M),
        ∃ ζ, φ (B.ofContMDiffSection s α) = B.ofContMDiffSection s
          (α + (∇₀).smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ))
    {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hκs : ∀ u v, κ u v = κ v u) {a b η η' : adTensorialForms G P I₀ IG 1}
    (ha : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection a ∈ (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M))
    (hb : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection b ∈ (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M))
    (hη : φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection a)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (hη' : φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection b)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) :
    atiyahBottForm hκ o a b = atiyahBottForm hκ o η η' := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  -- On the thickening `φ` adds a coexact one-form.
  have key {c θ : adTensorialForms G P I₀ IG 1} (hc : adTensorialOneFormsEquivSection c ∈
        (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M))
      (hθ : φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection c)) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection θ)) :
      ∃ r ζ, adTensorialOneFormsEquivSection r =
        (∇₀).smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ ∧ θ = c + r := by
    obtain ⟨ζ, hζ⟩ := hφ _ hc
    obtain ⟨r, hr⟩ := (adTensorialOneFormsEquivSection (P := P)).surjective
      ((∇₀).smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ)
    refine ⟨r, ζ, hr, (adTensorialOneFormsEquivSection (P := P)).injective ?_⟩
    rw [LinearEquiv.map_add, hr]
    exact B.ofContMDiffSection_injective s (hθ.symm.trans hζ)
  obtain ⟨r, ζ, hr, rfl⟩ := key ha hη
  obtain ⟨r', ζ', hr', rfl⟩ := key hb hη'
  exact (atiyahBottForm_add_add_of_eq_smoothExteriorCodifferential o hκ hΘ hκs hβ hcentral
    (CovariantDerivative.mem_kuranishiThickening.1 ha).1
    (CovariantDerivative.mem_kuranishiThickening.1 hb).1 hr hr').symm

include hβ in
/-- **The Atiyah–Bott form in Kuranishi's chart.** Let `Θ` be a connection form with central
curvature on a principal `G`-bundle `P` over a closed oriented Riemannian surface, with an
`Ad`-invariant inner product on the Lie algebra, and let `s > 1`. There is a chart `φ` as in
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`, which identifies
the thickening `𝓜` near `Θ` with an open subset of the space of harmonic `ad(P)`-valued one-forms
and moves the points of `𝓜` by coexact forms, such that `Ω(a, b) = Ω(η, η')` for every symmetric
invariant bilinear form `κ` on the Lie algebra and all points `a` and `b` of `𝓜`, where `η` and `η'`
are the one-forms with `φ a = η` and `φ b = η'` in `H^s`. -/
theorem exists_openPartialHomeomorph_atiyahBottForm_eq {ι : Type*} [Fintype ι]
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      φ ⁻¹' (((∇₀).harmonicOneForms (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) ∧
      (∀ α ∈ (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M),
        ∃ ζ, φ (B.ofContMDiffSection s α) = B.ofContMDiffSection s
          (α + (∇₀).smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ)) ∧
      ∀ (κ : EG →L[ℝ] EG →L[ℝ] ℝ)
        (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
          (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v),
        (∀ u v, κ u v = κ v u) → ∀ a b η η' : adTensorialForms G P I₀ IG 1,
          adTensorialOneFormsEquivSection a ∈
            (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) →
          adTensorialOneFormsEquivSection b ∈
            (∇₀).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) →
          φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection a)) =
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) →
          φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection b)) =
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') →
          atiyahBottForm hκ o a b = atiyahBottForm hκ o η η' := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hpre, hcoex⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hcentral B hs
  exact ⟨φ, h0, hφ0, hφ', hφ, hφs, hpre, hcoex, fun κ hκ hκs a b η η' ha hb hη hη' ↦
    atiyahBottForm_eq_of_apply_eq_add_smoothExteriorCodifferential o hβ hΘ hcentral B hcoex hκ hκs
      ha hb hη hη'⟩

end TauCeti.PrincipalBundle
