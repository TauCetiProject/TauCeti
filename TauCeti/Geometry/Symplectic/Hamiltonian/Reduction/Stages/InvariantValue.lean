/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal

import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Transport

/-!
# Reduction in stages at a coadjoint-invariant value

Let a Lie group `G` act on a symplectic manifold `(M, σ)` with a coadjoint-equivariant moment map
`μ : M → 𝔤*`, and let `c ∈ 𝔤*` be a value such that `μ' = μ - c` is again a coadjoint-equivariant
moment map; when `M` is nonempty, this says exactly that `c` is fixed by the coadjoint action
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_const_iff`). As in reduction in stages at zero
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`), the
groups are a pair of homomorphisms of Lie groups `K →ι G →p R`, where `K` acts on `M` through `ι`,
`p` and its differential `dp` are surjective and `ker dp ≤ range dι`; for a closed normal subgroup
`N`, take `K = N` and `R = G ⧸ N`. Reduction in stages at `c` reduces `μ'` in stages at `0`:

* **first**, by `K` acting on the level `Z₁ = μ'_K⁻¹(0)` of `μ'_K = μ' ∘ dι`, which is the level
  `μ_K⁻¹(c ∘ dι)` of the restricted moment map `μ_K = μ ∘ dι` at the restriction of `c`; with
  projection `π₁ : Z₁ → Q₁` and reduced form `η₁`, on which `R` acts with a moment map
  `μ₁ : Q₁ → 𝔯*` satisfying `μ₁ (π₁ z) ∘ dp = μ' z`;
* **then**, by `R` acting on the level `Z₂ = μ₁⁻¹(0)` at the residual value `0`, with projection
  `π₂ : Z₂ → Q₂` and reduced form `η₂`.

**Reduction in stages at `c`** says that the result is the direct reduction of `μ` at `c`: for a
surjective submersion `π : μ⁻¹(c) → Q` whose fibres are the `G`-orbits, with a form `η` such that
`π^* η = i^* σ`, there is a diffeomorphism `Φ : Q → Q₂` with `Φ (π z) = [[z]]` and `Φ^* η₂ = η`
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub`).
The orbit projection of `μ⁻¹(c)` onto the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G_c`,
with its reduced form, is such a presentation of the direct reduction: its fibres are the
`G`-orbits (`IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_levelSubMulAction`). As in
reduction in stages at zero, the theorem is stated for arbitrary presentations of the three reduced
spaces, and regularity is assumed only at the two stages: regularity of `c` for `μ` follows.

The level `μ⁻¹(c)` is the level `μ'⁻¹(0)`, and the identity of `M` restricts to a diffeomorphism
between them (`IsEquivariantMomentMap.levelDiffeomorph`). Composing `π` with it gives a
presentation of the direct reduction of `μ'` at `0`: a surjective submersion out of `μ'⁻¹(0)` whose
fibres are the `G`-orbits and which pulls `η` back to the restriction of `σ`. Reduction in stages
at zero for `μ'` then gives `Φ`.

All declarations are in the namespace `TauCeti.SmoothTwoForm`.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for a
  normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup IK ∞ K]
  {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
  [TopologicalSpace HR] {IR : ModelWithCorners ℝ ER HR}
  {R : Type*} [TopologicalSpace R] [ChartedSpace HR R] [Group R] [LieGroup IR ∞ R]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [MulAction K M] [ContMDiffSMul IK I' ∞ K M]
  {EQ₁ HQ₁ : Type*} [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [FiniteDimensional ℝ EQ₁]
  [TopologicalSpace HQ₁] {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} [IQ₁.Boundaryless]
  {Q₁ : Type*} [TopologicalSpace Q₁] [ChartedSpace HQ₁ Q₁] [IsManifold IQ₁ ∞ Q₁]
  [MulAction R Q₁] [ContMDiffSMul IR IQ₁ ∞ R Q₁]
  {EQ₂ HQ₂ : Type*} [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] [FiniteDimensional ℝ EQ₂]
  [TopologicalSpace HQ₂] {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂}
  {Q₂ : Type*} [TopologicalSpace Q₂] [ChartedSpace HQ₂ Q₂] [IsManifold IQ₂ ∞ Q₂]
  {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  {σ : SmoothTwoForm I' M} {μ μ' : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {ι : K →* G} {p : G →* R} {n₁ n₂ n : ℕ}

/-- **Reduction in stages at a coadjoint-invariant value.** Let `K →ι G →p R` be homomorphisms of
Lie groups, with `K` acting on `M` through `ι`, `p` and `dp : 𝔤 → 𝔯` surjective and
`ker dp ≤ range dι`, and let `μ' = μ - c` be a coadjoint-equivariant moment map along with `μ`.
Reduce `μ'` in two stages at `0`: by `K`, on the level `μ'_K⁻¹(0) = μ_K⁻¹(c ∘ dι)`, with projection
`π₁` and a form `η₁` such that `π₁^* η₁ = i₁^* σ`, on which `R` acts with moment map `μ₁`
satisfying `μ₁ (π₁ z) ∘ dp = μ' z`; then by `R` on `μ₁⁻¹(0)`, with projection `π₂` and a form `η₂`
such that `π₂^* η₂ = i₂^* η₁`. Let `π : μ⁻¹(c) → Q` be a surjective submersion whose fibres are the
`G`-orbits, with a form `η` such that `π^* η = i^* σ`, such as the orbit projection onto the
Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G_c`. Then there is a diffeomorphism
`Φ : Q → Q₂` with `Φ (π z) = [[z]]` and `Φ^* η₂ = η`. Regularity of `c` for `μ`, which gives
`μ⁻¹(c)` its manifold structure, follows from regularity at the two stages. -/
theorem exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub
    (hμ : σ.IsEquivariantMomentMap μ) (hμ' : σ.IsEquivariantMomentMap μ')
    (hμ'c : ∀ x, μ' x = μ x - c) (hι : MDifferentiableAt IK I ι 1)
    (hsmul : ∀ (k : K) (x : M), k • x = ι k • x) (hp : Surjective p)
    (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hker : LinearMap.ker (p.groupLieAlgebraMap I IR).toLinearMap ≤
      LinearMap.range (ι.groupLieAlgebraMap IK I).toLinearMap)
    (hreg₁ : ∀ x, (μ' x).comp (ι.groupLieAlgebraMap IK I).toLinearMap = 0 →
      Surjective ((hμ'.comp_monoidHom ι hι hsmul).differential x))
    (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra IK K) = n₁)
    (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
    {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
    (h₁ : η₁.IsEquivariantMomentMap μ₁) (hreg₂ : ∀ y, μ₁ y = 0 → Surjective (h₁.differential y))
    (hn₂ : finrank ℝ EQ₁ - finrank ℝ (GroupLieAlgebra IR R) = n₂)
    {π₁ : (hμ'.comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁}
    {π₂ : h₁.levelSubMulAction 0 → Q₂} {π : hμ.levelSubMulAction c → Q}
    {η₂ : SmoothTwoForm IQ₂ Q₂} {η : SmoothTwoForm IQ Q}
    (hπ₁surj : Surjective π₁) (hπ₁fib : ∀ z z', π₁ z = π₁ z' ↔ ∃ k : K, k • (z' : M) = z)
    (hπ₁G : ∀ (g : G) (z z' : (hμ'.comp_monoidHom ι hι hsmul).levelSubMulAction 0),
      (z' : M) = g • (z : M) → π₁ z' = p g • π₁ z)
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ' z)
    (hπ₂surj : Surjective π₂) (hπ₂fib : ∀ y y', π₂ y = π₂ y' ↔ ∃ r : R, r • (y' : Q₁) = y)
    (hπsurj : Surjective π) (hπfib : ∀ z z', π z = π z' ↔ ∃ g : G, g • (z' : M) = z) :
    letI := (hμ'.comp_monoidHom ι hι hsmul).levelSubMulActionChartedSpace 0 hreg₁ hn₁
    letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
    haveI := (hμ'.comp_monoidHom ι hι hsmul).isManifold_levelSubMulAction hreg₁ hn₁
    haveI := h₁.isManifold_levelSubMulAction hreg₂ hn₂
    ∀ (hπ₁ : Manifold.IsSubmersion 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ ∞ π₁),
      -- `c` is a regular value of `μ`, as `0` is one of `μ'`, which has the same differential.
      haveI hreg : ∀ x, μ x = c → Surjective (hμ.differential x) := fun x hx ↦ by
        rw [← congrFun (hμ'.differential_eq_differential hμ.toIsMomentMap) x]
        exact hμ'.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp hker
          hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁ x (by rw [hμ'c, hx, sub_self])
      letI := hμ.levelSubMulActionChartedSpace c hreg hn
      haveI := hμ.isManifold_levelSubMulAction hreg hn
      ∀ (hπ₂ : Manifold.IsSubmersion 𝓘(ℝ, Fin n₂ → ℝ) IQ₂ ∞ π₂)
        (hπ : Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) IQ ∞ π),
        SmoothForm.mpullback π₁ hπ₁.contMDiff η₁ = SmoothForm.mpullback Subtype.val
          ((hμ'.comp_monoidHom ι hι hsmul).isSmoothEmbedding_coe_levelSubMulAction hreg₁
            hn₁).contMDiff σ →
        SmoothForm.mpullback π₂ hπ₂.contMDiff η₂ = SmoothForm.mpullback Subtype.val
          (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ →
        SmoothForm.mpullback π hπ.contMDiff η = SmoothForm.mpullback Subtype.val
          (hμ.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        ∃ Φ : Q ≃ₘ⟮IQ, IQ₂⟯ Q₂,
          (∀ (z : hμ.levelSubMulAction c)
            (z₁ : (hμ'.comp_monoidHom ι hι hsmul).levelSubMulAction 0)
            (y : h₁.levelSubMulAction 0),
            (z₁ : M) = z → (y : Q₁) = π₁ z₁ → Φ (π z) = π₂ y) ∧
          SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  have hK := hμ'.comp_monoidHom ι hι hsmul
  let := hK.levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  have := hK.isManifold_levelSubMulAction hreg₁ hn₁
  have := h₁.isManifold_levelSubMulAction hreg₂ hn₂
  intro hπ₁
  -- `0` is a regular value of `μ'`, by reduction in stages at zero, so `c` is one of `μ`.
  have hreg' := hμ'.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp
    hker hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁
  have hreg : ∀ x, μ x = c → Surjective (hμ.differential x) := fun x hx ↦ by
    rw [← congrFun (hμ'.differential_eq_differential hμ.toIsMomentMap) x]
    exact hreg' x (by rw [hμ'c, hx, sub_self])
  let := hμ.levelSubMulActionChartedSpace c hreg hn
  have := hμ.isManifold_levelSubMulAction hreg hn
  let := hμ'.levelSubMulActionChartedSpace 0 hreg' hn
  have := hμ'.isManifold_levelSubMulAction hreg' hn
  intro hπ₂ hπ hη₁ hη₂ hη
  -- The identity of `M` restricts to a diffeomorphism `φ : μ'⁻¹(0) → μ⁻¹(c)`, and `π ∘ φ` is a
  -- presentation of the direct reduction of `μ'` at `0`.
  have hlevel : ∀ x, μ x = c ↔ μ' x = 0 := fun x ↦ by rw [hμ'c, sub_eq_zero]
  let φ := hμ'.levelDiffeomorph hμ hreg' hn hreg hn (Diffeomorph.refl I' M ∞) hlevel
  have hφ (z : hμ'.levelSubMulAction 0) : (φ z : M) = z :=
    (hμ'.coe_levelDiffeomorph_apply hμ hreg' hn hreg hn _ _ z).trans (by simp)
  have hφsymm (z : hμ.levelSubMulAction c) : (φ.symm z : M) = z :=
    (hμ'.coe_levelDiffeomorph_symm_apply hμ hreg' hn hreg hn _ _ z).trans (by simp)
  have hπφ : Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) IQ ∞ (π ∘ ⇑φ) :=
    φ.isLocalDiffeomorph.isSubmersion_comp hπ
  -- `π ∘ φ` pulls `η` back to the restriction of `σ` to `μ'⁻¹(0)`, since `i ∘ φ = i'`.
  have hπφη : SmoothForm.mpullback (π ∘ ⇑φ) hπφ.contMDiff η = SmoothForm.mpullback Subtype.val
      (hμ'.isSmoothEmbedding_coe_levelSubMulAction hreg' hn).contMDiff σ := by
    have hσ : SmoothForm.mpullback _ (Diffeomorph.refl I' M ∞).contMDiff σ = σ := by
      simp only [Diffeomorph.coe_refl, SmoothForm.mpullback_id, LinearMap.id_apply]
    have hcomp := SmoothForm.mpullback_mpullback φ π φ.contMDiff hπ.contMDiff η
    have hval := SmoothForm.mpullback_mpullback_of_comp_eq φ.contMDiff
      (hμ.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
      (hμ'.isSmoothEmbedding_coe_levelSubMulAction hreg' hn).contMDiff
      (Diffeomorph.refl I' M ∞).contMDiff
      (hμ'.coe_comp_levelDiffeomorph hμ hreg' hn hreg hn _ _) σ
    rw [hη] at hcomp
    rw [hσ] at hval
    exact hcomp.symm.trans hval
  obtain ⟨Φ, hΦ, hΦη⟩ := hμ'.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range hι hsmul
    hp hdp hker hreg₁ hn₁ hn h₁ hreg₂ hn₂ hπ₁surj hπ₁fib hπ₁G hμ₁ hπ₂surj hπ₂fib
    (hπsurj.comp φ.surjective) (fun z z' ↦ (hπfib (φ z) (φ z')).trans (by rw [hφ, hφ]))
    hπ₁ hπ₂ hπφ hη₁ hη₂ hπφη
  refine ⟨Φ, fun z z₁ y hz₁ hy ↦ ?_, hΦη⟩
  -- A point `z` of `μ⁻¹(c)` is the image under `φ` of the same point of `μ'⁻¹(0)`.
  simpa only [comp_apply, Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply] using
    hΦ (φ.symm z) z₁ y (hz₁.trans (hφsymm z).symm) hy

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
