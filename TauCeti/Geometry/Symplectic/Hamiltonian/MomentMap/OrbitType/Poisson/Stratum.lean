/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Stratum
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Basic

/-!
# The orbit-type strata of a singular reduced space are Poisson

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with equivariant momentum map `μ : M → 𝔤*`, and let `K` be a subgroup of `G`.
For a value `c ∈ 𝔤*`, the orbit-type piece `P ⊆ μ⁻¹(c)` of points with stabilizer `K` projects
onto the stratum `P / W` of the singular reduced space, where `W` is the faithful quotient of
`N_{G_c}(K)` acting on `P`. The stratum is a smooth manifold (`isManifold_orbitTypeStratum`, in
the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) and carries a unique symplectic
form `ω_K` with `π^* ω_K = i^* σ` for the orbit projection `π : P → P / W` and the inclusion
`i : P → M` (`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`, in the same
namespace).
The smooth functions on the singular reduced space are, following Arms, Cushman and Gotay, the
quotient `C^∞(M)^G / I_Z` of the `G`-invariant smooth functions by those vanishing on the level
`Z = μ⁻¹(S)`, for a set of values `S` such as `{c}` or the coadjoint orbit of `c`
(`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`). This file shows that the strata
are Poisson subspaces of the singular reduced space, in the sense of Lerman and Sjamaar:

* **Reduced functions on a stratum.** A smooth map on `M` whose restriction to `P` is invariant
  under `N_{G_c}(K)`, such as a `G`-invariant one, has a unique reduced function on the stratum,
  a map `f'` with `f ∘ i = f' ∘ π`, and `f'` is smooth
  (`existsUnique_contMDiff_comp_coe_eq_comp_quotientMk_orbitTypeStratum`).
* **Brackets.** For a nondegenerate form `η` on the stratum with `π^* η = i^* σ`, the Poisson
  bracket of two `G`-invariant functions restricts on `P` to the Poisson bracket for `η` of their
  reduced functions (`poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum`). This is the
  pointwise statement `poissonBracket_eq_of_mpullback_eq_of_range_eq_inf_fixedTangentSubspace` (in
  the namespace `TauCeti.SmoothTwoForm.IsMomentMap`) at every point of the piece, whose tangent
  spaces are `ker dμ ∩ (T M)^K`.
* **The restriction homomorphism.** For a symplectic `η` as above, passing to reduced functions is
  a Lie algebra homomorphism `ψ` from the invariant Poisson Lie subalgebra `C^∞(M)^G` to the
  Poisson Lie algebra of the stratum, characterized by `(ψ f) ∘ π = f ∘ i`, whose kernel consists
  of the invariant functions vanishing on `P` (`exists_lieHom_mem_ker_iff_orbitTypeStratum`), by
  the criterion `TauCeti.SmoothTwoForm.exists_lieHom_of_forall_exists_comp_eq` for reduction
  homomorphisms applied to the two previous items. Its kernel thus contains the vanishing ideal
  `I_Z` of every level `Z = μ⁻¹(S)` with `c ∈ S`, so it factors through a Lie algebra homomorphism
  `C^∞(M)^G / I_Z → C^∞(P / W)`: restriction from the singular reduced space to each stratum is a
  Poisson map (`exists_lieHom_quotient_levelVanishingLieIdeal_orbitTypeStratum`).

These are the stratified analogues of the regular case, where the whole reduced space
`μ⁻¹(c) / G_c` is a symplectic manifold and the kernel of the restriction homomorphism is exactly
`I_Z` for `Z = μ⁻¹(c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal`). No
compactness of `K` and no regularity of `c` is needed.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `existsUnique_contMDiff_comp_coe_eq_comp_quotientMk_orbitTypeStratum`: invariant smooth
  functions descend to smooth functions on the strata.
* `poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum`: the Poisson bracket of invariant
  functions restricts on each stratum to the bracket of the reduced functions.
* `exists_lieHom_mem_ker_iff_orbitTypeStratum`: the restriction to a stratum is a Lie algebra
  homomorphism, whose kernel consists of the invariant functions vanishing on the piece.
* `exists_lieHom_quotient_levelVanishingLieIdeal_orbitTypeStratum`: the restriction from the
  singular reduced space `C^∞(M)^G / I_Z` to each stratum is a Lie algebra homomorphism.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definition 1.12 (stratified symplectic spaces), Theorem 2.1 (each stratum is
  symplectic) and Proposition 3.1 with its proof (the bracket of invariant functions on `M`
  restricts to the brackets of the strata).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 7 and Corollary 14 (the inclusions of the strata are Poisson).
* J. M. Arms, R. H. Cushman, M. J. Gotay, *A universal reduction procedure for Hamiltonian group
  actions*, in *The Geometry of Hamiltonian Systems* (T. Ratiu, ed.), MSRI Publications 22,
  Springer, 1991, 33–51.
-/

public section

noncomputable section

open MulAction Module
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
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} {K : Subgroup G} {d : ℕ}
  {c : Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (D : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP (h.orbitTypeLevelSubMulAction K d c)]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)]
  (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
    (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M))

/-! ### Reduced functions on a stratum -/

section Descent

variable {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] {m : ℕ∞ω}

/-- **Reduced functions on a stratum are smooth.** If `f` is a `C^m` map on `M` with `m ≤ ∞` and
`f ∘ i = f' ∘ π` for the inclusion `i` of the orbit-type piece of the level `μ⁻¹(c)` and the
orbit projection `π` onto its stratum, then `f'` is `C^m`. -/
theorem contMDiff_of_comp_coe_eq_comp_quotientMk_orbitTypeStratum (hm : m ≤ ∞) {f : M → Y}
    (hf : ContMDiff I' IY m f)
    {f' : orbitRel.Quotient
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) → Y}
    (hff' : f ∘ Subtype.val = f' ∘ Quotient.mk (orbitRel
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c))) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) IY m f' := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  refine ((h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff_comp_iff
    Quotient.mk_surjective hm).1 ?_
  rw [← hff']
  exact hf.comp (hP.contMDiff.of_le hm)

/-- **Invariant functions descend to the strata.** A `C^m` map `f` on `M`, with `m ≤ ∞`, whose
restriction to the orbit-type piece of the level `μ⁻¹(c)` is invariant under `N_{G_c}(K)`, such as
a `G`-invariant map, has a unique reduced function on the stratum: a map `f'` with
`f ∘ i = f' ∘ π`, and `f'` is `C^m`. -/
theorem existsUnique_contMDiff_comp_coe_eq_comp_quotientMk_orbitTypeStratum (hm : m ≤ ∞)
    {f : M → Y} (hf : ContMDiff I' IY m f)
    (hfK : ∀ (k : ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c))
      (z : h.orbitTypeLevelSubMulAction K d c), f ↑(k • z) = f z) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    ∃! f' : orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c) → Y,
      ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP) IY m f' ∧
        f ∘ Subtype.val = f' ∘ Quotient.mk (orbitRel
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c)) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  obtain ⟨f', ⟨hf', hcomp⟩, huniq⟩ :=
    (h.isSubmersion_quotientMk_orbitTypeStratum D hP).existsUnique_contMDiff_comp_eq
      Quotient.mk_surjective hm (hf.comp (hP.contMDiff.of_le hm)) fun z z' hzz' ↦ by
        -- Points with the same image are related by an element of the Weyl group, which is
        -- represented by an element of `N_{G_c}(K)`.
        obtain ⟨q, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzz'.symm))
        induction q using QuotientGroup.induction_on with | H k =>
        rw [quotientKerToPermHom_mk_smul]
        exact (hfK k z).symm
  exact ⟨f', ⟨hf', hcomp.symm⟩, fun f'' hf'' ↦ huniq f'' ⟨hf''.1, hf''.2.symm⟩⟩

end Descent

/-! ### Poisson brackets on a stratum -/

/-- **The Poisson bracket restricts to the strata.** Let `K` preserve `σ`, let the orbit-type
piece `P` of the level `μ⁻¹(c)` have tangent spaces `ker dμ ∩ (T M)^K`, and let `η` be a
nondegenerate two-form on the stratum `P / W` with `π^* η = i^* σ`, such as the reduced symplectic
form. Let `f` and `g` be `C¹` functions on `M` with reduced functions `f'` and `g'` on the stratum,
`f ∘ i = f' ∘ π` and `g ∘ i = g' ∘ π`, where `g` is `G`-invariant. Then the Poisson bracket of `f`
and `g` restricts on `P` to the Poisson bracket of `f'` and `g'` for `η`:
`{f, g} ∘ i = {f', g'}_η ∘ π`. -/
theorem poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum (hσ : σ.IsNondegenerate)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M))
    {f g : M → ℝ} (hf : ContMDiff I' 𝓘(ℝ) 1 f) (hg : ContMDiff I' 𝓘(ℝ) 1 g)
    (hgG : ∀ (a : G) (x : M), g (a • x) = g x)
    {f' g' : orbitRel.Quotient
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) → ℝ}
    (hff' : f ∘ Subtype.val = f' ∘ Quotient.mk (orbitRel
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c)))
    (hgg' : g ∘ Subtype.val = g' ∘ Quotient.mk (orbitRel
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c))) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∀ η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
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
      σ.poissonBracket f g ∘ Subtype.val =
        η.poissonBracket f' g' ∘ Quotient.mk (orbitRel
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c)) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  have hsub := h.isSubmersion_quotientMk_orbitTypeStratum D hP
  intro η hη hpi
  funext z
  -- The invariant function `g` is constant along the fundamental vector fields.
  have hinv (ξ : GroupLieAlgebra I G) :
      mvfderiv I' g z (InfinitesimalAction.fundamental I G I' M ξ z) = 0 := by
    rw [InfinitesimalAction.fundamental_apply]
    exact mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
      ((hg (z : M)).mdifferentiableAt one_ne_zero)
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (n := ∞) (z : M)).mdifferentiableAt
        (by simp))
      (fun a ↦ hgG a z) ξ
  exact (h.toIsMomentMap.poissonBracket_eq_of_mpullback_eq_of_range_eq_inf_fixedTangentSubspace
    hσK hP.contMDiff hsub.contMDiff hpi (hrange z) hσ hη hff' hgg'
    ((hf (z : M)).mdifferentiableAt one_ne_zero)
    ((h.contMDiff_of_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP (by simp) hf
      hff').mdifferentiableAt one_ne_zero)
    ((hg (z : M)).mdifferentiableAt one_ne_zero)
    ((h.contMDiff_of_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP (by simp) hg
      hgg').mdifferentiableAt one_ne_zero)
    (hsub.surjective_mfderiv (by simp) z) (fun k _ y ↦ hgG k y) hinv).symm

/-! ### The restriction homomorphism to a stratum -/

/-- **Restriction to a stratum is a Lie algebra homomorphism.** Let `G` act by symplectomorphisms
of a symplectic form `σ`, let the orbit-type piece `P` of the level `μ⁻¹(c)` have tangent spaces
`ker dμ ∩ (T M)^K`, and let `η` be a symplectic form on the stratum `P / W` with `π^* η = i^* σ`,
such as the reduced symplectic form. Then passing to reduced functions, `f ↦ f'` with
`f ∘ i = f' ∘ π`, is a Lie algebra homomorphism `ψ` from the invariant Poisson Lie subalgebra
`C^∞(M)^G` to the Poisson Lie algebra of `η`, whose kernel consists of the invariant functions
vanishing on `P`. -/
theorem exists_lieHom_mem_ker_iff_orbitTypeStratum (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M)) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∀ (η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c))) (hη : η.IsSymplectic),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff η =
        SmoothForm.mpullback Subtype.val hP.contMDiff σ →
      ∃ ψ : invariantPoissonLieSubalgebra I G hσ hσG →ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη,
        (∀ f, f ∈ ψ.ker ↔ ∀ z : h.orbitTypeLevelSubMulAction K d c,
          σ.poissonLieAlgebraEquiv hσ f z = 0) ∧
        ∀ (f : invariantPoissonLieSubalgebra I G hσ hσG) (z : h.orbitTypeLevelSubMulAction K d c),
          η.poissonLieAlgebraEquiv hη (ψ f)
              (Quotient.mk (orbitRel
                (↥(Subgroup.normalizer (K : Set G) ⊓
                    (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
                  (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
                    (Lie.coadjointRepresentation ℝ I G).stabilizer c)
                    (h.orbitTypeLevelSubMulAction K d c)).ker)
                (h.orbitTypeLevelSubMulAction K d c)) z) =
            σ.poissonLieAlgebraEquiv hσ f z := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  intro η hη hpi
  -- Invariant smooth functions have smooth reduced functions on the stratum, and the reduced
  -- function of a bracket is the bracket of the reduced functions.
  exact exists_lieHom_of_forall_exists_comp_eq hσ hη
    (invariantPoissonLieSubalgebra I G hσ hσG) Quotient.mk_surjective
    (fun f ↦ (h.existsUnique_contMDiff_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP le_rfl
      (σ.poissonLieAlgebraEquiv hσ f).contMDiff
      fun k z ↦ mem_invariantPoissonLieSubalgebra_iff.1 f.property k z).exists)
    fun f g _ _ _ _ hff' hgg' ↦ h.poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP
      hσ.isNondegenerate (fun k _ ↦ hσG k) hrange
      ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.of_le (by simp))
      ((σ.poissonLieAlgebraEquiv hσ g).contMDiff.of_le (by simp))
      (mem_invariantPoissonLieSubalgebra_iff.1 g.property) hff' hgg' η hη.isNondegenerate hpi

/-- **The strata are Poisson subspaces of the singular reduced space.** Under the hypotheses of
`exists_lieHom_mem_ker_iff_orbitTypeStratum`, let `S` be a set of values containing `c`, such as
`{c}` or the coadjoint orbit of `c`. Then restriction to the stratum `P / W` induces a Lie algebra
homomorphism from the Lie algebra `C^∞(M)^G / I_Z` of the singular reduced space, for the level
`Z = μ⁻¹(S)`, to the Poisson Lie algebra of `η`: it sends the class of `f` to the reduced function
`f'` with `f ∘ i = f' ∘ π`. -/
theorem exists_lieHom_quotient_levelVanishingLieIdeal_orbitTypeStratum
    [BoundarylessManifold I' M] (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M))
    {S : Set (Dual ℝ (GroupLieAlgebra I G))} (hcS : c ∈ S) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∀ (η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c))) (hη : η.IsSymplectic),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff η =
        SmoothForm.mpullback Subtype.val hP.contMDiff σ →
      ∃ ψ : (invariantPoissonLieSubalgebra I G hσ hσG ⧸
          h.toIsMomentMap.levelVanishingLieIdeal hσ hσG S) →ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη,
        ∀ (f : invariantPoissonLieSubalgebra I G hσ hσG) (z : h.orbitTypeLevelSubMulAction K d c),
          η.poissonLieAlgebraEquiv hη (ψ (LieSubmodule.Quotient.mk f))
              (Quotient.mk (orbitRel
                (↥(Subgroup.normalizer (K : Set G) ⊓
                    (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
                  (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
                    (Lie.coadjointRepresentation ℝ I G).stabilizer c)
                    (h.orbitTypeLevelSubMulAction K d c)).ker)
                (h.orbitTypeLevelSubMulAction K d c)) z) =
            σ.poissonLieAlgebraEquiv hσ f z := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  intro η hη hpi
  obtain ⟨ψ, hker, hψ⟩ := h.exists_lieHom_mem_ker_iff_orbitTypeStratum D hP hσ hσG hrange η hη hpi
  -- A function vanishing on the level vanishes on the piece, which lies in it.
  refine ⟨LieIdeal.liftQ _ ψ fun f hf ↦ (hker f).2 fun z ↦
    (IsMomentMap.mem_levelVanishingLieIdeal_iff h.toIsMomentMap).1 hf ?_,
    fun f z ↦ by rw [LieIdeal.liftQ_apply]; exact hψ f z⟩
  rw [Set.mem_preimage, (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.2]
  exact hcS

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
