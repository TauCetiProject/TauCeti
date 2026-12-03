/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.WedgePow
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.Volume.Polynomial

/-!
# Reduced volumes are polynomial over a convex set of regular values

Let a compact Lie group `G` act smoothly on a manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ : M → 𝔤*` for the fundamental vector fields, `ι_{ξ_M} σ = d μ_ξ`, as
for a Hamiltonian torus action. Suppose that `μ` is proper, read in a basis `b` of `𝔤`, and let `U`
be a convex set of values over which every point is a regular point of `μ`, such as a chamber of
regular values of a torus moment map. Fix `c₀ ∈ U` and a presentation `i₀ : P₀ → M` of the level
`μ⁻¹(c₀)` on which `G` acts freely and properly, so that the reduced space `B₀ = P₀ ⧸ G` is a
compact manifold, oriented by `o` in dimension `2 n`, with reduced form `ω₀`. Let `A` be a
connection form of the principal bundle `P₀ → B₀`, and let `F₁, …, F_r` be closed two-forms on `B₀`
whose pullbacks to `P₀` are the components `⟨b_i^*, F_A⟩` of its curvature in the basis `b`.

The Duistermaat–Heckman variation
(`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`) identifies,
through a diffeomorphism `Θ_c : B₀ ≃ B_c` of reduced spaces induced by an equivariant
diffeomorphism of levels, the reduced class at `c ∈ U` with the affine class

`Θ_c^* [ω_c] = [ω₀] + Σ (c - c₀)(b i) [F_i]`.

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

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.integralTopForm_mpullback_volumeForm_eq_add`: along an
  identification of reduced spaces through a level homotopy, the reduced volume at `c₁` is the
  volume of the class `[ω₀] + [F]` of the Duistermaat–Heckman variation.
* `exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: over a convex set of regular values, the reduced volumes
  are given by one polynomial of total degree at most half the dimension of the reduced spaces.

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
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) {n : ℕ} :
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
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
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
  rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk, ← map_add,
    ← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff] at hcls
  -- Pulling back the volume form is taking the volume form of the pulled-back form, and the
  -- integral of a wedge power of a closed form only depends on its class.
  rw [SmoothForm.coe_mpullback,
    mpullback_volumeForm (SmoothForm.coe_mpullback Θ Θ.contMDiff ω₁).symm]
  have key := SmoothForm.integralTopForm_wedgePow_eq_of_sub_mem_exactForms (m := n) o
    (closedForms.mpullback Θ Θ.contMDiff 2 ⟨ω₁, hω₁⟩).property hcls
  rw [closedForms.coe_mpullback, wedgePow_eq_factorial_smul_volumeForm,
    wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul, Submodule.coe_smul,
    integralTopForm_smul, integralTopForm_smul] at key
  exact mul_left_cancel₀ (by positivity) key

/-- **Reduced volumes are polynomial over a convex set of regular values.** Let a compact Lie group
`G` act on `M`, preserving a closed two-form `σ`, with a `G`-invariant moment map `μ`, proper when
read in a basis `b` of `𝔤`. Let `U` be a convex set of values over which every point is a regular
point of `μ`, with `c - c₀` fixed by the coadjoint action for `c ∈ U`, as for every value of a
torus. Let the level `μ⁻¹(c₀)`, `c₀ ∈ U`, be presented by a `G`-equivariant smooth embedding
`i₀ : P₀ → M` on which `G` acts freely and properly, let `o` orient the reduced space `P₀ ⧸ G` in
dimension `2 n`, let `ω₀` be its reduced form, and let `F_i` be closed two-forms on it whose
pullbacks are the components `⟨b_i^*, F_A⟩` of the curvature of a connection form `A` of
`P₀ → P₀ ⧸ G`.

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
    {U : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hU : Convex ℝ U) (hc₀ : c₀ ∈ U)
    (hreg : ∀ x, μ x ∈ U → Surjective (h.differential x))
    (hUc : ∀ c ∈ U, ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c - c₀) = c - c₀)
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
  have : CompactSpace P₀ := by
    have hlevel : μ ⁻¹' {c₀} = (fun x i ↦ μ x (b i)) ⁻¹' {fun i ↦ c₀ (b i)} := by
      ext x
      simpa only [mem_preimage, mem_singleton_iff] using
        ⟨fun hx ↦ hx ▸ rfl, fun hx ↦ b.ext fun i ↦ congrFun hx i⟩
    rw [← isCompact_univ_iff, hi₀.isEmbedding.isInducing.isCompact_iff, image_univ, hi₀μ,
      hlevel]
    exact hμp.isCompact_preimage isCompact_singleton
  -- The polynomial is the volume of the affine class `[ω₀] + Σ (c - c₀)(b i) [F_i]`.
  have hFsum (a : ι → ℝ) : ∑ i, a i • F i ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2 :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hF i)
  -- In the basis `b`, the pairing of `ν ∈ 𝔤*` with the curvature descends to `Σ ν(b i) F_i`.
  have hFν (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) (∑ i, ν (b i) • F i) =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (gaugeCurvature β (orbitConnectionForm A)) := by
    simp only [map_sum, map_smul, hFA]
    refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    have key (w : GroupLieAlgebra I G) : ∑ i, ν (b i) * b.coord i w = ν w := by
      conv_rhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
    simp only [Submodule.coe_sum, Submodule.coe_smul, SmoothForm.coe_mapCoeff, Finset.sum_apply,
      Pi.smul_apply, sum_apply, smul_apply, RoughForm.mapCoeff_apply, smul_eq_mul]
    -- The values of the curvature lie in `E`, which `GroupLieAlgebra I G` and the fibres of the
    -- trivial bundle unfold to, so `LinearMap.coe_toContinuousLinearMap'` does not match them by
    -- rewriting; `LinearMap.toContinuousLinearMap f` applies as `f` by unification instead.
    exact key _
  obtain ⟨P, hP, hPc⟩ := exists_totalDegree_le_integralTopForm_volumeForm_eq_eval o
    (β := ω₀ - ∑ i, c₀ (b i) • F i) (F := F) (U := univ)
    (σ := fun a ↦ ω₀ - ∑ i, c₀ (b i) • F i + ∑ i, a i • F i)
    (fun a _ ↦ Submodule.add_mem _ (Submodule.sub_mem _ hω₀ (hFsum _)) (hFsum a))
    (fun a _ ↦ by simp)
  refine ⟨P, hP, fun c hc P₁ _ _ _ _ _ _ _ i₁ hi₁ hi₁G hi₁μ ↦ ?_⟩
  -- Identify the levels over the segment from `c₀` to `c` and apply the variation there.
  obtain ⟨e, Φ, he, hΦ, hΦμ, hΦG, hΦ₀, hΦ₁⟩ := h.exists_equivariant_diffeomorph_and_homotopy hμG b
    hμp (fun x hx ↦ hreg x (hU.segment_subset hc₀ hc hx)) hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  refine ⟨e, he, fun {ω₁} hω₁ h₁ ↦ ?_⟩
  rw [integralTopForm_mpullback_volumeForm_eq_add h hσ hσinv hi₀.contMDiff hi₁.contMDiff e he hΦ
    hΦμ hΦG hΦ₀ hΦ₁ hA hβ (hUc c hc) o hω₀ hω₁ (hFsum fun i ↦ (c - c₀) (b i)) h₀ h₁
    (hFν (c - c₀)), ← hPc _ (mem_univ _)]
  congr 3
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
    LinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

end IsMomentMap

end SmoothTwoForm

end TauCeti
