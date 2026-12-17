/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Geometry.Manifold.DeRham.Integration.WedgePow
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Integral
public import TauCeti.Geometry.Symplectic.Manifold.Volume.Polynomial

/-!
# Reduced volumes are polynomial over a star-shaped set of regular values

Let a compact Lie group `G` act smoothly on a manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ : M → 𝔤*` for the fundamental vector fields, `ι_{ξ_M} σ = -d μ_ξ`, as
for a Hamiltonian torus action. Suppose that `μ` is proper, read in a basis `b` of `𝔤`, and let `U`
be a set of values, star-shaped about a value `c₀`, over which every point is a regular point of
`μ`, such as a chamber of regular values of a torus moment map containing `c₀`. Assume that
`c₀ - c` is fixed by the coadjoint action of `G` for every `c ∈ U` (automatic for a torus). Fix a
presentation `i₀ : P₀ → M` of the level `μ⁻¹(c₀)` on which `G` acts freely and properly, so that
the reduced space `B₀ = P₀ ⧸ G` is a compact manifold, oriented by `o` in dimension `2 n`, with
reduced form `ω₀`. Let `A` be a connection form of the principal bundle `P₀ → B₀`, and let
`F₁, …, F_r` be closed two-forms on `B₀` whose pullbacks to `P₀` are the components `⟨b_i^*, F_A⟩`
of its curvature in the basis `b`.

The Duistermaat–Heckman variation
(`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`) identifies,
through a diffeomorphism `Θ_c : B₀ ≃ B_c` of reduced spaces induced by an equivariant
diffeomorphism of levels, the reduced class at `c ∈ U` with the affine class

`Θ_c^* [ω_c] = [ω₀] + Σ (c₀ - c)(b i) [F_i]`.

The symplectic volume `∫ ω^n / n!` of a closed two-form on a compact oriented manifold only depends
on its de Rham class, so the volume of `B_c`, computed on `B₀` through `Θ_c`, is the volume of this
affine class (`TauCeti.SmoothTwoForm.IsMomentMap.integralTopForm_mpullback_volumeForm_eq_add`), and
expanding the `n`-th power of the class shows that it is a polynomial of total degree at most `n` in
the coordinates `c (b i)` of `c`
(`exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`).
The polynomial is the same for every `c ∈ U`, every presentation of the level `μ⁻¹(c)` and every
reduced form on it. For a free Hamiltonian action of an `r`-dimensional torus on a `2 N`-dimensional
symplectic manifold, `n = N - r`.

These oriented volumes are the symplectic volumes of the reduced spaces, the total masses of their
Liouville measures `|ω_c^n / n!|`, up to sign. When the level `μ⁻¹(c₀)` is connected, so is `B₀`,
and the orientation `o` is either the symplectic orientation of `Θ_c^* ω_c` or its opposite. So the
polynomial computes the Liouville volume of every reduced space `B_c` up to a sign; the Liouville
volumes are positive, and along the segment from `c₀` to `c` inside `U` the polynomial cannot change
sign without vanishing. Hence, for nondegenerate reduced forms over `U`, the Liouville volumes
`vol(B_c, ω_c)` themselves are given by one polynomial of total degree at most `n` in the
coordinates `c (b i)`
(`exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). These are the volumes which, multiplied by `(2π)` to the
torus dimension, give the density of the Duistermaat–Heckman measure over free regular values
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`).

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.integralTopForm_mpullback_volumeForm_eq_add`: along an
  identification of reduced spaces through a level homotopy, the reduced volume at `c₁` is the
  volume of the class `[ω₀] + [F]` of the Duistermaat–Heckman variation.
* `exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: over a star-shaped set of regular values, the reduced volumes
  are given by one polynomial of total degree at most half the dimension of the reduced spaces.
* `exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: when the level `μ⁻¹(c₀)` is connected, the Liouville volumes
  of the reduced spaces over a star-shaped set of regular values are given by one polynomial.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

noncomputable section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀] [IsCancelSMul G P₀]
  {A : letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelFiberBundle I G I' P₀
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P₀))
      E 1} {β : E →L[ℝ] E →L[ℝ] E}

namespace IsMomentMap

/-- **Reduced volumes through a level homotopy.** In the setting of the Duistermaat–Heckman
variation `TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`, let
the reduced space `P₀ ⧸ G` be compact, oriented by `o` in dimension `2 n`. Then the symplectic
volume of the reduced form `ω₁` at `c₁`, computed on `P₀ ⧸ G` through the induced diffeomorphism
`Θ : P₀ ⧸ G ≃ P₁ ⧸ G`, is the volume of the class `[ω₀] + [F]`:
`∫ Θ^* (ω₁ ^ n / n!) = ∫ (ω₀ + F) ^ n / n!`. -/
theorem integralTopForm_mpullback_volumeForm_eq_add
    [CompactSpace (MulAction.orbitRel.Quotient G P₀)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
    [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : ContMDiff I' J ∞ i₀) (hi₁ : ContMDiff I' J ∞ i₁)
    (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    {Φ : P₀ × Icc (0 : ℝ) 1 → M} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = i₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P₀
      letI := orbitRelFiberBundle I G I' P₀
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₀ - c₁) = c₀ - c₁) {n : ℕ} :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelQuotientChartedSpace I G I' P₁
    ∀ (o : Manifold.Orientation 𝓘(ℝ, QuotientModelSpace E E')
        (MulAction.orbitRel.Quotient G P₀) (Fin (2 * n)))
      {ω₀ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₁) ℝ 2},
      ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 →
      ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 →
      F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) ω₀ =
        SmoothForm.mpullback i₀ hi₀ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₁))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)) ω₁ =
        SmoothForm.mpullback i₁ hi₁ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₀ - c₁))
          (gaugeCurvature β (orbitConnectionForm A)) →
      integralTopForm o (SmoothForm.mpullback
          (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he)
          (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he).contMDiff
          (volumeForm ω₁ n)).val =
        integralTopForm o (volumeForm (ω₀ + F) n).val := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ := orbitRelQuotientChartedSpace I G I' P₁
  intro o ω₀ F ω₁ hω₀ hω₁ hFc h₀ h₁ hF
  set Θ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  -- The variation `Θ^* [ω₁] = [ω₀] + [F]` says that `Θ^* ω₁ - (ω₀ + F)` is exact.
  have hcls := h.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm hσ hσinv hi₀ hi₁ e he hΦ hΦμ
    hΦG hΦ₀ hΦ₁ hA hβ hc hω₀ hω₁ hFc h₀ h₁ hF
  simp only [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk, ← map_add,
    deRhamCohomology.mk_eq_mk_iff] at hcls
  -- Pulling back the volume form is taking the volume form of the pulled-back form, and the
  -- integral of a wedge power of a closed form only depends on its class.
  rw [SmoothForm.coe_mpullback,
    mpullback_volumeForm (SmoothForm.coe_mpullback Θ Θ.contMDiff ω₁).symm]
  have key := SmoothForm.integralTopForm_wedgePow_eq_of_sub_mem_exactForms (m := n) o
    (closedForms.mpullback Θ Θ.contMDiff 2 ⟨ω₁, hω₁⟩).property hcls
  simp only [closedForms.coe_mpullback, wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul,
    integralTopForm_smul] at key
  exact mul_left_cancel₀ (by positivity) key

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ F] [IsManifold J ∞ M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ P₀] [MulAction G P₀] [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀]
  [IsCancelSMul G P₀] in
/-- A space embedded onto a level `μ⁻¹(c₀)` of a moment map that is proper when read in a basis of
`𝔤` is compact. -/
private theorem compactSpace_of_isProperMap {ι : Type*} {b : Module.Basis ι ℝ (GroupLieAlgebra I G)}
    (hμp : IsProperMap fun x i ↦ μ x (b i)) {i₀ : P₀ → M}
    (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀) (hi₀μ : range i₀ = μ ⁻¹' {c₀}) :
    CompactSpace P₀ := by
  have hlevel : μ ⁻¹' {c₀} = (fun x i ↦ μ x (b i)) ⁻¹' {fun i ↦ c₀ (b i)} := by
    ext x
    simpa only [mem_preimage, mem_singleton_iff] using
      ⟨fun hx ↦ hx ▸ rfl, fun hx ↦ b.ext fun i ↦ congrFun hx i⟩
  rw [← isCompact_univ_iff, hi₀.isEmbedding.isInducing.isCompact_iff, image_univ, hi₀μ, hlevel]
  exact hμp.isCompact_preimage isCompact_singleton

/-- **Reduced volumes are polynomial over a star-shaped set of regular values.** Let a compact Lie
group `G` act on `M`, preserving a closed two-form `σ`, with a `G`-invariant moment map `μ`, proper
when read in a basis `b` of `𝔤`. Let `U` be a set of values, star-shaped about `c₀` (for instance a
convex set containing `c₀`), over which every point is a regular point of `μ`, with `c₀ - c` fixed
by the coadjoint action for `c ∈ U`, as for every value of a torus. Let the level `μ⁻¹(c₀)` be
presented by a `G`-equivariant smooth embedding `i₀ : P₀ → M` on which `G` acts freely and
properly, let `o` orient the reduced space `P₀ ⧸ G` in dimension `2 n`, let `ω₀` be its reduced
form, and let `F_i` be closed two-forms on it whose pullbacks are the components `⟨b_i^*, F_A⟩` of
the curvature of a connection form `A` of `P₀ → P₀ ⧸ G`.

Then there is a polynomial `P` of total degree at most `n` in the coordinates `c (b i)` such that
for every `c ∈ U` and every presentation `i₁ : P₁ → M` of the level `μ⁻¹(c)` of the same kind, some
`G`-equivariant diffeomorphism `e : P₀ ≃ P₁` induces a diffeomorphism `Θ : P₀ ⧸ G ≃ P₁ ⧸ G` of
reduced spaces through which the symplectic volume of every reduced form `ω₁` on `P₁ ⧸ G` is `P(c)`:
`∫ Θ^* (ω₁ ^ n / n!) = P (c (b ·))`. -/
theorem exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval [T2Space M]
    [BoundarylessManifold J M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    {U : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hU : StarConvex ℝ c₀ U)
    (hreg : ∀ x, μ x ∈ U → Surjective (h.differential x))
    (hUc : ∀ c ∈ U, ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₀ - c) = c₀ - c)
    {i₀ : P₀ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    (hA : letI := orbitRelQuotientChartedSpace I G I' P₀
      letI := orbitRelFiberBundle I G I' P₀
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {n : ℕ} :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    ∀ (o : Manifold.Orientation 𝓘(ℝ, QuotientModelSpace E E')
        (MulAction.orbitRel.Quotient G P₀) (Fin (2 * n)))
      {ω₀ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {F : ι → SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2},
      ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 →
      (∀ i, F i ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2) →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) ω₀ =
        SmoothForm.mpullback i₀ hi₀.contMDiff σ →
      (∀ i, SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) (F i) =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (b.coord i))
          (gaugeCurvature β (orbitConnectionForm A))) →
      ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧ ∀ c ∈ U,
        ∀ (P₁ : Type u) [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁]
          [MulAction G P₁] [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]
          (i₁ : P₁ → M) (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁),
          (∀ (g : G) p, i₁ (g • p) = g • i₁ p) → range i₁ = μ ⁻¹' {c} →
          ∃ (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p),
            letI := orbitRelQuotientChartedSpace I G I' P₁
            ∀ {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E')
                (MulAction.orbitRel.Quotient G P₁) ℝ 2},
              ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 →
              SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₁))
                  (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)) ω₁ =
                SmoothForm.mpullback i₁ hi₁.contMDiff σ →
              integralTopForm o (SmoothForm.mpullback
                  (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he)
                  (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he).contMDiff
                  (volumeForm ω₁ n)).val =
                MvPolynomial.eval (fun i ↦ c (b i)) P := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  intro o ω₀ F hω₀ hF h₀ hFA
  have := Fintype.ofFinite ι
  -- The level `μ⁻¹(c₀)` is compact, since `μ` is proper, so the reduced space `P₀ ⧸ G` is too.
  have : CompactSpace P₀ := compactSpace_of_isProperMap hμp hi₀ hi₀μ
  -- The polynomial is the volume of the affine class `[ω₀] + Σ (c₀ - c)(b i) [F_i]`.
  have hFsum (a : ι → ℝ) : ∑ i, a i • F i ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hF i)
  -- In the basis `b`, the pairing of `ν ∈ 𝔤*` with the curvature descends to `Σ ν(b i) F_i`.
  have hFν (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) (∑ i, ν (b i) • F i) =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (gaugeCurvature β (orbitConnectionForm A)) := by
    -- The curvature is `E`-valued, and `GroupLieAlgebra I G` is the tangent space `E` at `1`.
    have hν : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
        ∑ i, ν (b i) • (LinearMap.toContinuousLinearMap (b.coord i) : E →L[ℝ] ℝ) := by
      conv_lhs => rw [← b.sum_dual_apply_smul_coord ν]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
    rw [hν]
    simp only [map_sum, map_smul, hFA, SmoothForm.mapCoeff_sum_left,
      SmoothForm.mapCoeff_smul_left, LinearMap.sum_apply, LinearMap.smul_apply]
  obtain ⟨P, hP, hPc⟩ := exists_totalDegree_le_integralTopForm_volumeForm_eq_eval o
    (β := ω₀ + ∑ i, c₀ (b i) • F i) (F := fun i ↦ -F i) (U := univ)
    (σ := fun a ↦ ω₀ + ∑ i, c₀ (b i) • F i - ∑ i, a i • F i)
    (fun a _ ↦ Submodule.sub_mem _ (Submodule.add_mem _ hω₀ (hFsum _)) (hFsum a))
    (fun a _ ↦ by simp [sub_eq_add_neg])
  refine ⟨P, hP, fun c hc P₁ _ _ _ _ _ _ _ i₁ hi₁ hi₁G hi₁μ ↦ ?_⟩
  -- Identify the levels over the segment from `c₀` to `c` and apply the variation there.
  obtain ⟨e, Φ, he, hΦ, hΦμ, hΦG, hΦ₀, hΦ₁⟩ := h.exists_equivariant_diffeomorph_and_homotopy hμG b
    hμp (fun x hx ↦ hreg x (hU.segment_subset hc hx)) hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  refine ⟨e, he, fun {ω₁} hω₁ h₁ ↦ ?_⟩
  rw [integralTopForm_mpullback_volumeForm_eq_add h hσ hσinv hi₀.contMDiff hi₁.contMDiff e he hΦ
    hΦμ hΦG hΦ₀ hΦ₁ hA hβ (hUc c hc) o hω₀ hω₁ (hFsum fun i ↦ (c₀ - c) (b i)) h₀ h₁
    (hFν (c₀ - c)), ← hPc _ (mem_univ _)]
  have hform : ω₀ + ∑ i, (c₀ - c) (b i) • F i =
      ω₀ + ∑ i, c₀ (b i) • F i - ∑ i, c (b i) • F i := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      LinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hform]

/-- **Reduced Liouville volumes are polynomial over a star-shaped set of regular values.** In the
setting of `exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, suppose that the
level `μ⁻¹(c₀)` is connected and that the reduced form `ω₀` on `P₀ ⧸ G` is nondegenerate, of
dimension `2 n`. Let every level `μ⁻¹(c)`, `c ∈ U`, be presented by a `G`-equivariant smooth
embedding `i c : P c → M` on which `G` acts freely and properly, with a nondegenerate reduced form
`τ c` on `P c ⧸ G`. Then the symplectic volumes of the reduced spaces, the total masses of their
Liouville measures, are given over `U` by one polynomial of total degree at most `n` in the
coordinates `c (b i)`: `vol(P c ⧸ G, τ c) = Q (c (b ·))`. -/
theorem exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval [T2Space M]
    [BoundarylessManifold J M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    {U : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hU : StarConvex ℝ c₀ U)
    (hreg : ∀ x, μ x ∈ U → Surjective (h.differential x))
    (hUc : ∀ c ∈ U, ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₀ - c) = c₀ - c)
    {i₀ : P₀ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    (hlevel : IsPreconnected (μ ⁻¹' {c₀}))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P₀
      letI := orbitRelFiberBundle I G I' P₀
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {n : ℕ}
    [Fact (Module.finrank ℝ (QuotientModelSpace E E') = 2 * n)]
    {P : Module.Dual ℝ (GroupLieAlgebra I G) → Type u} [∀ c, TopologicalSpace (P c)]
    [∀ c, ChartedSpace H' (P c)] [∀ c, IsManifold I' ∞ (P c)] [∀ c, MulAction G (P c)]
    [∀ c, ContMDiffSMul I I' ∞ G (P c)] [∀ c, ProperSMul G (P c)] [∀ c, IsCancelSMul G (P c)]
    [∀ c, MeasurableSpace (MulAction.orbitRel.Quotient G (P c))]
    [∀ c, BorelSpace (MulAction.orbitRel.Quotient G (P c))]
    [∀ c, LindelofSpace (MulAction.orbitRel.Quotient G (P c))] {i : ∀ c, P c → M}
    (hi : ∀ c ∈ U, Manifold.IsSmoothEmbedding I' J ∞ (i c))
    (hiG : ∀ c ∈ U, ∀ (g : G) p, i c (g • p) = g • i c p)
    (hiμ : ∀ c ∈ U, range (i c) = μ ⁻¹' {c}) :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI (c : Module.Dual ℝ (GroupLieAlgebra I G)) := orbitRelQuotientChartedSpace I G I' (P c)
    ∀ {ω₀ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {F : ι → SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {τ : ∀ c, SmoothTwoForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G (P c))},
      ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 → SmoothTwoForm.IsNondegenerate ω₀ →
      (∀ i, F i ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2) →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) ω₀ =
        SmoothForm.mpullback i₀ hi₀.contMDiff σ →
      (∀ i, SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) (F i) =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (b.coord i))
          (gaugeCurvature β (orbitConnectionForm A))) →
      (∀ c ∈ U, τ c ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2) →
      (∀ c ∈ U, (τ c).IsNondegenerate) →
      (∀ c (hc : c ∈ U), SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (P c)))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P c)) (τ c) =
        SmoothForm.mpullback (i c) (hi c hc).contMDiff σ) →
      ∃ Q : MvPolynomial ι ℝ, Q.totalDegree ≤ n ∧ ∀ c ∈ U,
        ((τ c).liouvilleMeasure n).real univ = MvPolynomial.eval (fun i ↦ c (b i)) Q := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ (c : Module.Dual ℝ (GroupLieAlgebra I G)) := orbitRelQuotientChartedSpace I G I' (P c)
  intro ω₀ F τ hω₀ hω₀nd hF h₀ hFA hτ hτnd hτσ
  have hn : Module.finrank ℝ (QuotientModelSpace E E') = 2 * n := Fact.out
  -- Read the reduced volumes through the symplectic orientation of `ω₀` on `P₀ ⧸ G`.
  obtain ⟨Q, hQ, hQc⟩ := h.exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval hσ
    hσinv hμG b hμp hU hreg hUc hi₀ hi₀G hi₀μ hA hβ (hω₀nd.volumeOrientation hn) hω₀ hF h₀ hFA
  have : CompactSpace P₀ := compactSpace_of_isProperMap hμp hi₀ hi₀μ
  have : PreconnectedSpace P₀ := ⟨by
    rw [← hi₀.isEmbedding.isInducing.isPreconnected_image, image_univ, hi₀μ]
    exact hlevel⟩
  have : PreconnectedSpace (MulAction.orbitRel.Quotient G P₀) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  -- The polynomial computes every reduced volume up to sign: the transported orientation is the
  -- symplectic orientation of `Θ^* τ c` or its opposite, as `P₀ ⧸ G` is connected.
  have habs (c : Module.Dual ℝ (GroupLieAlgebra I G)) (hc : c ∈ U) :
      ((τ c).liouvilleMeasure n).real univ = |MvPolynomial.eval (fun i ↦ c (b i)) Q| := by
    obtain ⟨e, he, hΘ⟩ := hQc c hc (P c) (i c) (hi c hc) (hiG c hc) (hiμ c hc)
    rw [← hΘ (hτ c hc) (hτσ c hc), (hτnd c hc).abs_integralTopForm_mpullback_volumeForm]
  -- The polynomial, multiplied by the sign of its value at `c₀`, computes every reduced volume.
  refine ⟨(SignType.sign (MvPolynomial.eval (fun i ↦ c₀ (b i)) Q) : ℝ) • Q,
    (MvPolynomial.totalDegree_smul_le _ Q).trans hQ, fun c hc ↦ ?_⟩
  rw [MvPolynomial.smul_eval, habs c hc, ← sign_mul_self]
  rcases isEmpty_or_nonempty P₀ with hP₀ | hP₀
  · -- Over an empty level all levels in `U` are empty, and every reduced volume vanishes.
    obtain ⟨e, -⟩ := hQc c hc (P c) (i c) (hi c hc) (hiG c hc) (hiμ c hc)
    have : IsEmpty (MulAction.orbitRel.Quotient G (P c)) :=
      ⟨fun y ↦ Quotient.inductionOn y fun p ↦ isEmptyElim (e.symm p)⟩
    have hzero := habs c hc
    rw [univ_eq_empty_iff.2 this, MeasureTheory.measureReal_empty, eq_comm, abs_eq_zero] at hzero
    simp [hzero]
  -- Otherwise every reduced volume is positive, so the polynomial has no zero on `U`.
  have hne (d : Module.Dual ℝ (GroupLieAlgebra I G)) (hd : d ∈ U) :
      MvPolynomial.eval (fun i ↦ d (b i)) Q ≠ 0 := by
    obtain ⟨e, -⟩ := hQc d hd (P d) (i d) (hi d hd) (hiG d hd) (hiμ d hd)
    have : CompactSpace (P d) := e.toHomeomorph.compactSpace
    have : Nonempty (MulAction.orbitRel.Quotient G (P d)) := ⟨Quotient.mk _ (e hP₀.some)⟩
    have := (hτnd d hd).isOpenPosMeasure_liouvilleMeasure (n := n)
    rw [← abs_ne_zero, ← habs d hd]
    exact (MeasureTheory.measureReal_ne_zero_iff isCompact_univ.measure_lt_top.ne).2
      (isOpen_univ.measure_ne_zero _ univ_nonempty)
  -- Along the segment from `c₀` to `c`, which lies in `U`, the polynomial has no zero, so it has
  -- the same sign at both ends.
  have hf : Continuous fun t : ℝ ↦ MvPolynomial.eval (fun i ↦ c₀ (b i) + t * (c - c₀) (b i)) Q :=
    (MvPolynomial.continuous_eval Q).comp (by fun_prop)
  have hsign : SignType.sign (MvPolynomial.eval (fun i ↦ c₀ (b i)) Q) =
      SignType.sign (MvPolynomial.eval (fun i ↦ c (b i)) Q) := by
    simpa using isPreconnected_Icc.sign_eq_of_continuousOn hf.continuousOn
      (fun t ht ↦ by simpa using hne _ (hU.add_smul_sub_mem hc ht.1 ht.2))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hsign]

end IsMomentMap

end SmoothTwoForm

end TauCeti
