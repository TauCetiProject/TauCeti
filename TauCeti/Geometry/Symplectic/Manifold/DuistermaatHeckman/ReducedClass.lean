/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Variation

/-!
# The Duistermaat–Heckman variation of reduced classes

Let a Lie group `G` act smoothly on a manifold `M` preserving a closed two-form `σ`, with moment
map `μ : M → 𝔤*` for the fundamental vector fields, `ι_{ξ_M} σ = d μ_ξ`. Let `G` also act freely
and properly on a boundaryless manifold `P`, and let `Φ : P × [0, 1] → M` be a smooth
`G`-equivariant homotopy along which `μ` moves linearly from `c₀` to `c₁`,

`μ (Φ (p, t)) = c₀ + t (c₁ - c₀)`,  `Φ (g • p, t) = g • Φ (p, t)`.

In the Duistermaat–Heckman setting, `P` is the level `μ⁻¹(c₀)` of a free action and `Φ` moves it
equivariantly through the levels `μ⁻¹(c₀ + t (c₁ - c₀))`, so that the orbit space `B = P ⧸ G`
models the reduced spaces at all these values. The reduced forms `ω₀` and `ω₁` read on `B` are the
two-forms with `π^* ω_i = Φ_i^* σ` for the orbit projection `π : P → B` and the end slices
`Φ_i = Φ (·, i)`.

This file proves that they differ by a curvature term and an exact form. Let `α` be a
`G`-invariant one-form on `P` with `α(ξ_P) = -(c₁ - c₀)(ξ)` on every fundamental vector field, and
let `F` be the two-form on `B` with `π^* F = d α`, which exists and is closed
(`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`). Then

`ω₁ = ω₀ + F + d γ`

for a one-form `γ` on `B`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`), so in de Rham cohomology
`[ω₁] = [ω₀] + [F]`
(`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add`). The proof compares two invariant
one-forms on `P` taking the same constant values on the fundamental vector fields: `α`, and the
homotopy operator `η = h (Φ^* σ)`, which is `G`-invariant because `Φ` is equivariant and `σ` is
invariant, takes the value `η(ξ_P) = -(c₁ - c₀)(ξ)`
(`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`) and satisfies
`d η = π^* (ω₁ - ω₀)` (`TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`). Their
difference `η - α` is basic, so it descends to a one-form `γ` on `B`, and `d γ` is the difference of
the two descended exterior derivatives
(`ProperSMul.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`).

The one-form `α` comes from a connection. For a connection form `A` of the principal bundle of
orbits `P → B`, read on `P` as `A_P` with `A_P(ξ_P) = -ξ`
(`ProperSMul.orbitConnectionForm`), and a value `c₁ - c₀` fixed by the coadjoint action, as for
every value of a torus, the pairing `α = ⟨c₁ - c₀, A_P⟩` is such a one-form, and `d α` is the
pairing `⟨c₁ - c₀, F_A⟩` with the curvature of `A_P`. Hence

`ω₁ = ω₀ + ⟨c₁ - c₀, F_A⟩ + d γ`,  `[ω₁] = [ω₀] + [⟨c₁ - c₀, F_A⟩]`

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`,
`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`). This is the
Duistermaat–Heckman variation `[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F]⟩` of the reduced symplectic
classes. The sign is that of the convention `ι_{ξ_M} σ = d μ_ξ` for the left action and of the
connection `A_P(ξ_P) = -ξ`, which is `A(ξ^right) = ξ` for the principal right action
`p · g = g⁻¹ • p`. Neither nondegeneracy of `σ` nor compactness of `P` is used, and the
identification of the levels with `P` through `Φ` is a hypothesis.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`: `ω₁ = ω₀ + F + d γ` for the
  descended exterior derivative `F` of an invariant one-form with `α(ξ_P) = -(c₁ - c₀)(ξ)`.
* `TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add`: `[ω₁] = [ω₀] + [F]`.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`,
  `TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`: the same with
  `F` the descended curvature pairing `⟨c₁ - c₀, F_A⟩` of a connection form.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P] [ProperSMul G P] [IsCancelSMul G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {Φ : P × Icc (0 : ℝ) 1 → M} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The Duistermaat–Heckman variation of reduced forms.** Let `σ` be a closed `G`-invariant
two-form on `M` with moment map `μ` for the fundamental vector fields, let `G` act freely and
properly on `P`, and let `Φ : P × [0, 1] → M` be a smooth `G`-equivariant homotopy along which `μ`
moves linearly from `c₀` to `c₁`. Let `ω₀` and `ω₁` be two-forms on the orbit space `P ⧸ G` whose
pullbacks along the orbit projection `π` are the pullbacks of `σ` along the end slices of `Φ`, and
let `F` be the two-form on `P ⧸ G` with `π^* F = d α` for a `G`-invariant one-form `α` on `P`
pairing every fundamental vector field `ξ_P` with `-(c₁ - c₀)(ξ)`. Then `ω₁ = ω₀ + F + d γ` for a
one-form `γ` on `P ⧸ G`. -/
theorem exists_eq_add_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ω₁ = ω₀ + F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F h₀ h₁ hF
  -- The homotopy operator `η = h (Φ^* σ)`, a smooth one-form on `P`.
  have hθ : IsSmoothForm (I'.prod (𝓡∂ 1)) ∞ (SmoothForm.mpullback Φ hΦ σ).val :=
    (SmoothForm.mpullback Φ hΦ σ).isSmoothForm
  let η : SmoothForm I' P ℝ 1 :=
    ⟨homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val,
      (IsSmoothForm.homotopyOperator hθ).mem_smoothBundleForms⟩
  -- `η` is invariant, since `Φ` is equivariant and `σ` is invariant.
  have hηinv (g : G) : SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) η = η := by
    have hσg := congrArg Subtype.val (hσinv g)
    rw [SmoothForm.coe_mpullback] at hσg
    have hηval : (η : RoughForm I' P ℝ 1) =
        homotopyOperator (TauCeti.mpullback (I'.prod (𝓡∂ 1)) J Φ σ.val) := by
      rw [← SmoothForm.coe_mpullback Φ hΦ σ]
    rw [SmoothForm.coe_mpullback] at hθ
    refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback, hηval]
    exact mpullback_homotopyOperator_mpullback_of_comp_eq (hΦ.mdifferentiable (by simp))
      (hθ.of_le (by simp))
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞) g).mdifferentiable
        (by simp))
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := ∞) g).mdifferentiable
        (by simp))
      hσg (hΦG g)
  -- `η` pairs `ξ_P` with `-(c₁ - c₀)(ξ)`, like `α`.
  have hη (p : P) (ξ : GroupLieAlgebra I G) :
      η.val p ![fundamentalVectorField I' ξ p] = (-(c₁ - c₀)) ξ :=
    (h.homotopyOperator_mpullback_apply_eq_neg hΦ hΦμ fun t ↦ by
      rw [InfinitesimalAction.fundamental_apply]
      exact mfderiv_fundamentalVectorField_zero_of_map_smul (hΦ.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) p).mdifferentiableAt
          (by simp)) (fun g ↦ hΦG g p t) ξ).trans
      (LinearMap.neg_apply _ _).symm
  -- `d η = π^* (ω₁ - ω₀)`, by the homotopy formula.
  have hdη : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
      (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) (ω₁ - ω₀) =
        mextDerivₗ I' 1 η :=
    Subtype.ext ((SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator hσ hΦ _ h₀ h₁).trans
      (mextDerivₗ_apply I' 1 η).symm)
  -- `η - α` descends to `γ`, and `ω₁ - ω₀ = F + d γ`.
  obtain ⟨γ, -, hγ⟩ := exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ hαinv hηinv
    (fun p ξ ↦ (hα p ξ).trans (LinearMap.neg_apply _ _).symm) hη hF hdη
  exact ⟨γ, by rw [add_assoc, ← hγ, add_sub_cancel]⟩

/-- **The Duistermaat–Heckman variation of reduced classes.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`, the de Rham classes of the
reduced forms on `P ⧸ G` satisfy `[ω₁] = [ω₀] + [F]`. -/
theorem deRhamCohomology_mk_eq_add
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩ =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F hω₀ hω₁ hFc h₀ h₁ hF
  obtain ⟨γ, hγ⟩ := exists_eq_add_add_mextDerivₗ h hσ hσinv hΦ hΦμ hΦG hαinv hα h₀ h₁ hF
  -- The difference of the two sides is the class of the exact form `d γ`.
  rw [← map_add, ← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  simp only [Submodule.coe_sub, Submodule.coe_add, hγ, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ γ

section ConnectionForm

variable {A : letI := orbitRelQuotientChartedSpace I G I' P
  letI := orbitRelFiberBundle I G I' P
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
  SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P))
    E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- **The Duistermaat–Heckman variation by the curvature of a connection.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`, let `A` be a connection form of
the principal bundle of orbits `P → P ⧸ G`, read on `P` as `A_P`, and suppose `c₁ - c₀` is fixed
by the coadjoint action, as for every value of a torus. If `F` is the two-form on `P ⧸ G` whose
pullback is the pairing `⟨c₁ - c₀, F_A⟩` of `c₁ - c₀` with the curvature of `A_P`, then
`ω₁ = ω₀ + F + d γ` for a one-form `γ` on `P ⧸ G`. -/
theorem exists_eq_add_add_mextDerivₗ_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ω₁ = ω₀ + F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F h₀ h₁ hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  -- The pairing `⟨c₁ - c₀, A_P⟩` is invariant and pairs `ξ_P` with `-(c₁ - c₀)(ξ)`.
  exact exists_eq_add_add_mextDerivₗ h hσ hσinv hΦ hΦμ hΦG
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c₁ - c₀)) h₀ h₁ hF

/-- **The Duistermaat–Heckman variation of reduced classes by the curvature of a connection.** In
the setting of `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`,
the de Rham classes of the reduced forms satisfy `[ω₁] = [ω₀] + [F]`, where `F` descends the
curvature pairing `⟨c₁ - c₀, F_A⟩`. -/
theorem deRhamCohomology_mk_eq_add_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩ =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F hω₀ hω₁ hFc h₀ h₁ hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  exact deRhamCohomology_mk_eq_add h hσ hσinv hΦ hΦμ hΦG
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c₁ - c₀)) hω₀ hω₁ hFc h₀ h₁ hF

end ConnectionForm

end IsMomentMap

end SmoothTwoForm

end TauCeti
