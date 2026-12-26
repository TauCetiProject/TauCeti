/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Decomposition
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Stratum
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.SmoothFunctions

/-!
# Smooth functions on a singular reduced space restrict to its strata

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let
`X = μ⁻¹(O) / G` be the singular reduced space at the coadjoint orbit `O` of a value `c ∈ 𝔤*`, with
its Poisson algebra `C^∞(X)` of smooth functions
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothFunctions`) and reduced bracket
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedPoissonBracket`). For an orbit-type stratum
`P / W` of `X`, with stratum map `j : P / W → X` (`orbitTypeStratumMap`), restriction along `j`

* takes `C^∞(X)` to smooth functions on the stratum (`contMDiff_comp_orbitTypeStratumMap`), and
* takes the reduced bracket to the Poisson bracket of the stratum's symplectic form
  (`reducedPoissonBracket_comp_orbitTypeStratumMap`).

This is the condition of Sjamaar and Lerman that the inclusions of the strata be Poisson maps.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `contMDiff_comp_orbitTypeStratumMap`, `reducedPoissonBracket_comp_orbitTypeStratumMap`:
  restriction to an orbit-type stratum is a map of Poisson algebras into its smooth functions.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definition 1.12 (stratified symplectic spaces, whose condition iii is that the
  inclusions of the strata are Poisson).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 (the reduced space at a locally closed coadjoint orbit).
-/

public section

noncomputable section

open Function MulAction Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} {c : Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ) [ProperSMul G M] {K : Subgroup G} {d : ℕ}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  (D : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) EN)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP (h.orbitTypeLevelSubMulAction K d c)]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)]
  (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
    (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M))

omit [ProperSMul G M] in
/-- If `f₁` lifts a function `F₁` on the reduced space, then on the orbit-type piece `P`, `f₁` is
`F₁ ∘ j` composed with the orbit projection onto the stratum, for the stratum map `j`. -/
private theorem comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk
    {F₁ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f₁ : M → ℝ}
    (hF₁ : ∀ x : h.orbitPreimageSubMulAction c, F₁ (Quotient.mk _ x) = f₁ x) :
    f₁ ∘ Subtype.val = (F₁ ∘ h.orbitTypeStratumMap K d c) ∘ Quotient.mk (orbitRel
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c)) :=
  funext fun y ↦ by rw [comp_apply, comp_apply, comp_apply, orbitTypeStratumMap_mk, hF₁]

/-- **Smooth functions on the reduced space restrict to smooth functions on the strata**: for
`F ∈ C^∞(X)`, the function `F ∘ j` on the stratum `P / W` is smooth, for the stratum map
`j : P / W → X`. -/
theorem contMDiff_comp_orbitTypeStratumMap
    {F₁ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, EN)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) 𝓘(ℝ) ∞
      (F₁ ∘ h.orbitTypeStratumMap K d c) := by
  obtain ⟨f₁, hf₁, -, hF₁⟩ := h.mem_reducedSmoothFunctions_iff.1 hF₁
  exact h.contMDiff_of_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP le_rfl hf₁
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₁)

/-- **Restriction to a stratum is a Poisson map.** Let the orbit-type piece `P` of the level
`μ⁻¹(c)` have tangent spaces `ker dμ ∩ (T M)^K`, and let `η` be a nondegenerate two-form on the
stratum `P / W` with `π^* η = i^* σ`, such as the reduced symplectic form. Then for smooth
functions `F₁`, `F₂` on the reduced space `X`, restricting along the stratum map `j : P / W → X`
takes the reduced bracket to the Poisson bracket of `η`:
`{F₁, F₂} ∘ j = {F₁ ∘ j, F₂ ∘ j}_η`. -/
theorem reducedPoissonBracket_comp_orbitTypeStratumMap [BoundarylessManifold I' M]
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M))
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∀ η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, EN)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c)),
      η.IsNondegenerate →
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff η =
        SmoothForm.mpullback Subtype.val hP.contMDiff σ →
      h.reducedPoissonBracket c F₁ F₂ ∘ h.orbitTypeStratumMap K d c =
        η.poissonBracket (F₁ ∘ h.orbitTypeStratumMap K d c)
          (F₂ ∘ h.orbitTypeStratumMap K d c) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  intro η hη hπ
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := h.mem_reducedSmoothFunctions_iff.1 hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := h.mem_reducedSmoothFunctions_iff.1 hF₂
  -- On the piece, `{f₁, f₂}` is the bracket for `η` of the reduced functions `F₁ ∘ j`, `F₂ ∘ j`.
  have key := h.poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP hσ
    (fun k _ ↦ hσG k) hrange (hf₁.of_le (by simp)) (hf₂.of_le (by simp)) hf₂G
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₁)
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₂) η hη hπ
  funext q
  induction q using Quotient.inductionOn with | h y =>
  rw [comp_apply, orbitTypeStratumMap_mk,
    h.reducedPoissonBracket_mk hσ hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂]
  exact congrFun key y

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
