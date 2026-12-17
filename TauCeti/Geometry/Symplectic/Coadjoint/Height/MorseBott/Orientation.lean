/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect

/-!
# Complex orientations of the normal bundles of heights on coadjoint orbits

Let `G` be a compact Lie group with Lie algebra `𝔤`, let `ν ∈ 𝔤*`, and let `O = G ⧸ G_ν` be its
coadjoint orbit, with the Kirillov–Kostant–Souriau form and the orbit map `μ : O → 𝔤*`, a momentum
map for the action of `G`. For `X ∈ 𝔤` the height `f_X = ⟨μ, X⟩` is a component of `μ`, so it is
a Morse–Bott function. When `X` is not regular its critical submanifolds have positive dimension:
for a maximal torus `T` with Lie algebra `𝔱` and `X ∈ 𝔱`, they are the orbits `Z_G(X) · [n_w]` of
the Weyl group points under the adjoint stabilizer of `X`, indexed by the double coset space
`W_X \ W / W_μ` (`TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`).

This file orients the normal bundles of the critical submanifolds of `f_X`, for every `X`. Let
`i : S → O` be a nondegenerate critical submanifold of `f_X` along which `f_X` and `-f_X` have
constant indices `r` and `r'`. A `G`-invariant almost complex structure `K` on `O` compatible with
the Kirillov–Kostant–Souriau form exists, and it preserves the Hessian of `f_X` along the critical
set (`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_of_invariant`). So `K`
induces complex structures on the negative normal bundle `ν⁻`, of rank `r`, and on the positive
normal bundle `ν⁺`, of rank `r'`, relative to the normal metric of a `K`-invariant metric
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalComplexStructure` and
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.positiveNormalComplexStructure`), and
their complex orientations orient both bundles
(`exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply` and
`exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`, in the
namespace `Module.Dual`). Orientability of `ν⁻` does not depend on the fibre metric
(`nonempty_vectorBundleOrientation_negativeNormalSpace_iff`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).

On the critical orbit through the Weyl group point `[n_w]`, in a root-plane decomposition of `𝔤`
with planes of dimension two and roots `α_i`, the ranks are `r = 2 #{i | α_i(w μ) α_i(X) > 0}`
(`TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`) and
`r' = 2 #{i | α_i(w μ) α_i(X) < 0}`
(`TauCeti.IsRootPlaneDecomposition.index_neg_eq_two_mul_card_of_mem_range`), so the complex ranks
of `ν⁻` and `ν⁺` are the numbers of root planes on which `f_X` decreases and increases away from the
orbit; the root planes with `α_i(w μ) ≠ 0` and `α_i(X) = 0` are tangent to it. Crossing the level of
the orbit attaches the disc bundle of `ν⁻`, and its orientation identifies the homology across the
level with integral coefficients
(`nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`, in the
namespace `Module.Dual`).

## Main results

In the namespace `Module.Dual`:

* `exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`: the
  negative normal bundle of a critical submanifold of `f_X` is oriented, relative to some smooth
  fibre metric.
* `exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`: the
  positive normal bundle of a critical submanifold of `f_X` is oriented, relative to some smooth
  fibre metric.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Section 4 (the negative normal bundles of the critical sets
  of the components of a momentum map are complex).
-/

public section

open Bundle Module TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

namespace Module.Dual

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G) (hn : (∞ : ℕ∞ω) ≠ 0)
  {F₀ H₀ S₀ P₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold J₀ ∞ S₀] [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [FiniteDimensional ℝ P₀]
  {i₀ : SmoothEmbedding J₀
    𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞ S₀
    (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)}
  (hi₀ : i₀.IsNondegenerateCriticalSubmanifold fun y ↦
    (coadjointRepresentation ℝ I G).orbitMap ν y X)
  (hdim : finrank ℝ P₀ =
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) -
      finrank ℝ F₀)

/-- **The negative normal bundles of heights on coadjoint orbits are orientable.** Let `G` be a
compact Lie group, `ν ∈ 𝔤*` and `X ∈ 𝔤`, and let `i` be a nondegenerate critical submanifold of
the height `f_X = ⟨μ, X⟩` on the coadjoint orbit `O = G ⧸ G_ν`, of constant index `r`. Then there
is a smooth fibre metric `g` on the normal bundle of `i` relative to which the negative normal
bundle of `i` is oriented, by the complex orientation that a `G`-invariant almost complex structure
compatible with the Kirillov–Kostant–Souriau form induces. No regularity of `X` is assumed. -/
theorem exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply
    {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) (i₀ s) = r) :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.NegativeNormalBundleOrientation hn
        (ν.contMDiff_orbitMap_coadjointRepresentation_apply X) hdim g hr) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The height is a component of the momentum map `μ` of the coadjoint orbit, for its
  -- Kirillov–Kostant–Souriau form, which `G` preserves.
  exact ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
    |>.exists_nonempty_negativeNormalBundleOrientation
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate
      (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hn hi₀ hdim hr

/-- **The positive normal bundles of heights on coadjoint orbits are orientable.** Let `G` be a
compact Lie group, `ν ∈ 𝔤*` and `X ∈ 𝔤`, and let `i` be a nondegenerate critical submanifold of
the height `f_X = ⟨μ, X⟩` on the coadjoint orbit `O = G ⧸ G_ν`, along which `-f_X` has constant
index `r'`. Then there is a smooth fibre metric `g` on the normal bundle of `i` relative to which
the positive normal bundle of `i` is oriented, by the complex orientation that a `G`-invariant
almost complex structure compatible with the Kirillov–Kostant–Souriau form induces. No regularity
of `X` is assumed. -/
theorem exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply
    {r' : ℕ}
    (hr' : ∀ s, manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (-fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) (i₀ s) = r') :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.PositiveNormalBundleOrientation hn
        (ν.contMDiff_orbitMap_coadjointRepresentation_apply X) hdim g hr') := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The height is a component of the momentum map `μ` of the coadjoint orbit, for its
  -- Kirillov–Kostant–Souriau form, which `G` preserves.
  exact ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
    |>.exists_nonempty_positiveNormalBundleOrientation
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate
      (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hn hi₀ hdim hr'

end Module.Dual
