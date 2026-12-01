/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Shifting
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal

/-!
# Reduction in stages at an arbitrary value

Let a Lie group `G` act smoothly and properly on a manifold `M` with a form `σ` preserved by the
action and a coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c ∈ 𝔤*` be a regular value of
`μ` whose coadjoint stabilizer `G_c` acts freely on the level `μ⁻¹(c)`, and let `O = G ⧸ G_c` be
the coadjoint orbit of `c`, with its Kirillov–Kostant–Souriau form `ω_KKS`. Reduction in stages at
a value fixed by the coadjoint action
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub`)
reduces `μ - c` in stages at zero. When `c` is not fixed by the coadjoint action, `μ - c` is not
equivariant and the first stage is not preserved by `G`. This file treats that case through the
shifting construction.

The diagonal action of `G` on `M × O⁻ = (M × O, σ ⊞ (-ω_KKS))` has the coadjoint-equivariant
moment map `Ψ(x, o) = μ(x) - ι_O(o)` (`IsEquivariantMomentMap.prod_neg_coadjointOrbitForm`), and
the map `Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c`, `(x, g G_c) ↦ [g⁻¹ • x]`, is a surjective submersion whose fibres
are the `G`-orbits and which pulls a reduced form `η` of `μ⁻¹(c) ⧸ G_c`, `π^* η = i^* σ`, back to
the restriction of `σ ⊞ (-ω_KKS)` to `Ψ⁻¹(0)`
(`IsEquivariantMomentMap.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph`,
`IsEquivariantMomentMap.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul`,
`IsEquivariantMomentMap.mpullback_orbitFiberProductProj_comp_levelDiffeomorph`). So it presents
the direct reduction of `M × O⁻` at zero by `G`, with reduced space `μ⁻¹(c) ⧸ G_c` itself.

Now reduce `M × O⁻` in stages at zero, along a pair of homomorphisms of Lie groups `K →ι G →p R`
as in reduction in stages at zero
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`); for a
closed normal subgroup `N` these are `K = N` and `R = G ⧸ N`:

* **first**, by `K` acting on the level `Z₁ = Ψ_K⁻¹(0)` of the restricted moment map
  `Ψ_K = Ψ ∘ dι`, the pairs `(x, o)` with `μ(x) = ι_O(o)` on `𝔨`, with projection
  `π₁ : Z₁ → Q₁` and reduced form `η₁`, on which `R` acts with a moment map `μ₁ : Q₁ → 𝔯*`
  satisfying `μ₁ (π₁ z) ∘ dp = Ψ z`;
* **then**, by `R` acting on the level `Z₂ = μ₁⁻¹(0)` at the residual value `0`, with projection
  `π₂ : Z₂ → Q₂` and reduced form `η₂`.

**Reduction in stages at an arbitrary value** says that the result is the reduction of `M` at
`c`: there is a diffeomorphism `Φ : μ⁻¹(c) ⧸ G_c → Q₂` with `Φ [x] = [[(x, G_c)]]` and
`Φ^* η₂ = η`
(`exists_diffeomorph_quotientMk_eq_and_mpullback_eq_prod_neg_coadjointOrbitForm`).
The point `(x, G_c)` lies in `Ψ⁻¹(0)` because `ι_O(G_c) = c = μ(x)`, so the formula is the image
of the stages comparison `[(x, G_c)] ↦ [[(x, G_c)]]` under the shifting map, which sends
`(x, G_c)` to `[x]`.

The hypotheses of each stage are those of reduction in stages at zero for `M × O⁻`: regularity of
`0` for `Ψ_K` and for `μ₁`, and presentations `π₁`, `π₂` of the two stages, surjective
submersions whose fibres are the orbits of `K` and of `R`. Regularity of `0` for `Ψ` is not
assumed, since it follows from regularity of `c` for `μ`
(`IsEquivariantMomentMap.forall_differential_surjective_prod_neg_coadjointOrbitForm`). The
hypotheses on the direct reduction are those of the Marsden–Weinstein–Meyer theorem at `c`.
Neither closedness nor nondegeneracy of `σ` is needed.

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

## Main results

* `exists_diffeomorph_quotientMk_eq_and_mpullback_eq_prod_neg_coadjointOrbitForm`:
  **reduction in stages at an arbitrary value**, through the shifting construction.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for a
  normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages, and the shifting trick for reduction at other
  levels).
-/

public section

noncomputable section

open Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

/-- **Reduction in stages at an arbitrary value.** Let `G` act properly on `(M, σ)` preserving
`σ`, with a coadjoint-equivariant moment map `μ`, let `c` be a regular value of `μ` whose coadjoint
stabilizer `G_c`, with the Lie group structure `d`, acts freely on the level `μ⁻¹(c)`, and let
`O = G ⧸ G_c` be the coadjoint orbit of `c`. Let `K` act on `M × O` through a homomorphism
`ι : K →* G`, and let `p : G →* R` be a surjective homomorphism whose differential `dp` is
surjective with `ker dp ≤ range dι`; for a closed normal subgroup `N ⊲ G`, these are `K = N` and
`R = G ⧸ N`. Reduce `M × O⁻ = (M × O, σ ⊞ (-ω_KKS))`, with the shifting moment map
`Ψ(x, o) = μ(x) - ι_O(o)`, in stages at zero:

* let `0` be a regular value of `Ψ_K = Ψ ∘ dι`, and `π₁ : Ψ_K⁻¹(0) → Q₁` a surjective submersion
  onto a manifold with an action of `R`, whose fibres are the `K`-orbits, with
  `π₁ (g • z) = p g • π₁ z`, carrying a form `η₁` with `π₁^* η₁ = i₁^* (σ ⊞ (-ω_KKS))` and a
  coadjoint-equivariant moment map `μ₁` of `R` with `μ₁ (π₁ z) ∘ dp = Ψ z`;
* let `0` be a regular value of `μ₁`, and `π₂ : μ₁⁻¹(0) → Q₂` a surjective submersion whose fibres
  are the `R`-orbits, carrying a form `η₂` with `π₂^* η₂ = i₂^* η₁`.

Let `η` be a reduced form of the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) ⧸ G_c` of `M` at
`c`, `π^* η = i^* σ`. Then there is a diffeomorphism `Φ : μ⁻¹(c) ⧸ G_c → Q₂` with
`Φ [x] = [[(x, G_c)]]` and `Φ^* η₂ = η`. -/
theorem exists_diffeomorph_quotientMk_eq_and_mpullback_eq_prod_neg_coadjointOrbitForm
    -- All binders are local to the theorem rather than section variables: the unused section
    -- variable check walks the large proof term once for each section variable.
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
    {EQ₁ HQ₁ : Type*} [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [FiniteDimensional ℝ EQ₁]
    [TopologicalSpace HQ₁] {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} [IQ₁.Boundaryless]
    {Q₁ : Type*} [TopologicalSpace Q₁] [ChartedSpace HQ₁ Q₁] [IsManifold IQ₁ ∞ Q₁]
    [MulAction R Q₁] [ContMDiffSMul IR IQ₁ ∞ R Q₁]
    {EQ₂ HQ₂ : Type*} [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] [FiniteDimensional ℝ EQ₂]
    [TopologicalSpace HQ₂] {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂}
    {Q₂ : Type*} [TopologicalSpace Q₂] [ChartedSpace HQ₂ Q₂] [IsManifold IQ₂ ∞ Q₂]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} {ι : K →* G} {p : G →* R} {n₁ n₂ n n₀ : ℕ}
    [MulAction K (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)]
    [ContMDiffSMul IK (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) ∞ K
      (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)]
    (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hreg : ∀ x, μ x = c → Surjective (h.differential x))
    [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
    (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
    (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
    (hn₀ : finrank ℝ (E' × Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) - finrank ℝ (GroupLieAlgebra I G) = n₀)
    (hι : MDifferentiableAt IK I ι 1)
    (hsmul : ∀ (k : K) (q : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c),
      k • q = ι k • q)
    (hp : Surjective p) (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hker : LinearMap.ker (p.groupLieAlgebraMap I IR).toLinearMap ≤
      LinearMap.range (ι.groupLieAlgebraMap IK I).toLinearMap)
    (hreg₁ : ∀ q : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      (μ q.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c q.2).comp
          (ι.groupLieAlgebraMap IK I).toLinearMap = 0 →
        Surjective (((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι hsmul).differential q))
    (hn₁ : finrank ℝ (E' × Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) - finrank ℝ (GroupLieAlgebra IK K) = n₁)
    {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
    (h₁ : η₁.IsEquivariantMomentMap μ₁) (hreg₂ : ∀ y, μ₁ y = 0 → Surjective (h₁.differential y))
    (hn₂ : finrank ℝ EQ₁ - finrank ℝ (GroupLieAlgebra IR R) = n₂)
    {π₁ : ((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁}
    {π₂ : h₁.levelSubMulAction 0 → Q₂} {η₂ : SmoothTwoForm IQ₂ Q₂}
    (hπ₁surj : Surjective π₁)
    (hπ₁fib : ∀ z z', π₁ z = π₁ z' ↔ ∃ k : K,
      k • (z' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = z)
    (hπ₁G : ∀ (g : G)
      (z z' : ((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι hsmul).levelSubMulAction 0),
      (z' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = g • (z : M × _) →
        π₁ z' = p g • π₁ z)
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap =
      μ (z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1 -
        (Lie.coadjointRepresentation ℝ I G).orbitMap c (z : M × _).2)
    (hπ₂surj : Surjective π₂) (hπ₂fib : ∀ y y', π₂ y = π₂ y' ↔ ∃ r : R, r • (y' : Q₁) = y) :
    letI := ((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι
      hsmul).levelSubMulActionChartedSpace 0 hreg₁ hn₁
    letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := ((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι
      hsmul).isManifold_levelSubMulAction hreg₁ hn₁
    haveI := h₁.isManifold_levelSubMulAction hreg₂ hn₂
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ (hπ₁ : IsSubmersion 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ ∞ π₁) (hπ₂ : IsSubmersion 𝓘(ℝ, Fin n₂ → ℝ) IQ₂ ∞ π₂)
      (η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c))),
      SmoothForm.mpullback π₁ hπ₁.contMDiff η₁ = SmoothForm.mpullback Subtype.val
        (((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι
          hsmul).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff
        (σ.prod (-c.coadjointOrbitForm)) →
      SmoothForm.mpullback π₂ hπ₂.contMDiff η₂ = SmoothForm.mpullback Subtype.val
        (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ →
      letI := h.levelSubMulActionChartedSpace c hreg hn
      haveI := h.isManifold_levelSubMulAction hreg hn
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
      ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)), IQ₂⟯ Q₂,
        (∀ (x : h.levelSubMulAction c)
          (z₁ : ((h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι hsmul).levelSubMulAction 0)
          (y : h₁.levelSubMulAction 0),
          (z₁ : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) =
              ((x : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) →
            (y : Q₁) = π₁ z₁ → Φ (Quotient.mk _ x) = π₂ y) ∧
        SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  have hK := (h.prod_neg_coadjointOrbitForm c).comp_monoidHom ι hι hsmul
  let _ := hK.levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := hK.isManifold_levelSubMulAction hreg₁ hn₁
  have := h₁.isManifold_levelSubMulAction hreg₂ hn₂
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  intro hπ₁ hπ₂ η hη₁ hη₂ hη
  -- The shifting map `(x, g G_c) ↦ [g⁻¹ • x]` presents the direct reduction of `M × O⁻` at zero.
  obtain ⟨Φ, hΦ, hΦη⟩ :=
    (h.prod_neg_coadjointOrbitForm c).exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range
    hι hsmul hp hdp hker hreg₁ hn₁ hn₀ h₁ hreg₂ hn₂ hπ₁surj hπ₁fib hπ₁G hμ₁ hπ₂surj hπ₂fib
    ((h.orbitFiberProductProj_surjective b).comp
      (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).surjective)
    (h.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul hreg hn₀ b) hπ₁ hπ₂
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b) hη₁ hη₂
    (h.mpullback_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b hG η hη)
  refine ⟨Φ, fun x z₁ y hz₁ hy ↦ ?_, hΦη⟩
  -- The point `(x, G_c)` lies in `Ψ⁻¹(0)`, and the shifting map sends it to `[x]`.
  let z : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :=
    ⟨((x : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)),
      h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.2 ((h.apply_eq_orbitMap_iff (g := 1)).2
        (by simpa using h.mem_levelSubMulAction.1 x.property))⟩
  have hz : h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b z) =
      Quotient.mk _ x := by
    rw [h.orbitFiberProductProj_eq b _ (g := 1)
      (congrArg Prod.snd (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b z)).symm]
    exact congrArg _ (Subtype.ext (by simp [z]))
  rw [← hz]
  exact hΦ z z₁ y hz₁ hy

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
