/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.LocallyFree

/-!
# The Duistermaat–Heckman variation on the slice presentations of locally free levels

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*`,
`ι_{ξ_M} σ = d μ_ξ`, and let the segment `[c₀, c₁]` of `𝔤*` lie in an open set of values over
which every point is a regular point of `μ`. Then `G` acts locally freely, but possibly not
freely, on the levels `L_i = μ⁻¹(c_i)`, and the reduced spaces `L_i ⧸ G` are orbifolds. Such an
orbifold is presented by étale groupoids built from slices: for a map `s : X → L₀` whose slice
map `(g, x) ↦ g • s x` is a local diffeomorphism `G × X → L₀`, the pullback of the action groupoid
`G ⋉ L₀` along `s` has the points of `X` as objects and the elements `g` with `g • s x = s y` as
arrows from `x` to `y`. It presents the open subset `G • s(X) / G` of `L₀ ⧸ G`, which is all of
`L₀ ⧸ G` when `s` meets every orbit. The forms on this open subset are the invariant forms of the
presentation, the forms on `X` with equal pullbacks along the source and the target
(`TauCeti.Quiver.invariantForms`). This file carries the Duistermaat–Heckman variation from the
levels to these presentations.

* **Reduced forms of a level on a presentation.** If `f : P → M` is a smooth `G`-equivariant map
  into one level of `μ`, such as the inclusion of a level, then for every family of slices `s` of
  `P`, the form `(f ∘ s)^* σ` is an invariant form of the slice presentation along `s`
  (`mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`). This is the reduced form of
  the level, read on the presentation.
* **Identifying the two presentations.** The equivariant transport of levels along a smooth
  equivariant homotopy `Φ` through the levels gives a `G`-equivariant diffeomorphism
  `e : L₀ ≃ L₁`, the end of `Φ`. A family of slices `s` of `L₀` is carried to the family of slices
  `e ∘ s` of `L₁` (`TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul`), whose slice
  presentation has the same objects and the same arrows; it has the same invariant forms
  (`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`). So `e` identifies the
  orbifold presentations of the open subsets `G • s(X) / G` of `L₀ ⧸ G` and `G • e(s(X)) / G` of
  `L₁ ⧸ G` built from corresponding slices, every label being kept, including those acting
  trivially on the slices. The reduced form of `L₁` on this common presentation is
  `(ι₁ ∘ e ∘ s)^* σ`, that of `L₀` is `(ι₀ ∘ s)^* σ`.
* **The variation.** If `c₁ - c₀` is fixed by the coadjoint action, as for every value of a torus,
  then for every connection form `A` on `L₀`, `A(ξ_{L₀}) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`,

  `(ι₁ ∘ e ∘ s)^* σ = (ι₀ ∘ s)^* σ + ⟨c₁ - c₀, d (s^* A)⟩ + d β`

  for an invariant one-form `β` of the presentation, and the curvature term
  `⟨c₁ - c₀, d (s^* A)⟩` is an invariant form of the presentation as well
  (`exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`).

The declarations named without a namespace above are in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`; the reduced forms of a level are treated in
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation`.

All the forms in the variation identity are invariant forms of the slice presentation, and
`β` is one too, so this is the identity
`[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F]⟩` in the cohomology of the complex of invariant forms of the
slice presentation of the open subset `G • s(X) / G` of the reduced space, with `F` the curvature
read on the slices; for a torus `F = d A`. On the principal bundle `X × G` of the presentation the
form `s^* A` is the restriction of the slice connection `TauCeti.sliceConnectionForm` to the unit
section
(`TauCeti.mpullback_prodMk_one_sliceConnectionForm`). The sign is that of the conventions
`ι_{ξ_M} σ = d μ_ξ` and `A(ξ_L) = -ξ`. No freeness of the action is assumed, and nondegeneracy of
`σ` is not used.

## Main results

The result is in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`: the
  Duistermaat–Heckman variation on the slice presentation of a locally free level.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}]

/-- **The Duistermaat–Heckman variation on the slice presentations of a locally free level.** Let
a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a closed
two-form `σ`, with a `G`-invariant moment map `μ` for the fundamental vector fields which is proper
when read in the continuous dual `𝔤*`. Let the segment `[c₀, c₁]` lie in an open set `U` of values
over which every point is a regular point of `μ`, and let the levels `L_i = μ⁻¹(c_i)` carry
manifold structures for which their inclusions `ι_i` are equivariant smooth embeddings. Suppose
`c₁ - c₀` is fixed by the coadjoint action, as for every value of a torus. The action on the levels
need not be free.

Then there is a `G`-equivariant diffeomorphism `e : L₀ ≃ L₁`, joined to the inclusion of `L₀` by a
smooth equivariant homotopy `Φ : L₀ × [0, 1] → M` through the levels,
`μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`, with the following property. Let `A`
be a `𝔤`-valued one-form on `L₀` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{L₀}) = -ξ`, and let
`s : X → L₀`, on any manifold `X`, be a family of slices: its slice map `(g, x) ↦ g • s x` is a
smooth local diffeomorphism `G × X → L₀`. Then the curvature term `⟨c₁ - c₀, d (s^* A)⟩` is an
invariant form of the slice presentation along `s`, and

`(ι₁ ∘ e ∘ s)^* σ = (ι₀ ∘ s)^* σ + ⟨c₁ - c₀, d (s^* A)⟩ + d β`

for an invariant one-form `β` of that presentation. The reduced forms `(ι₀ ∘ s)^* σ` and
`(ι₁ ∘ e ∘ s)^* σ` are invariant forms of the presentation by
`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`,
and `e ∘ s` is a family of slices of `L₁` whose slice presentation has the same invariant forms by
`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`. -/
theorem exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hU : IsOpen U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x)
    (hseg : segment ℝ (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E)
      (LinearMap.toContinuousLinearMap c₁) ⊆ U)
    (h₀ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₀} → M))
    (h₁ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₁} → M))
    (hG₀ : ∀ (g : G) (z : {x : M // μ x = c₀}),
      ((g • z : {x : M // μ x = c₀}) : M) = g • (z : M))
    (hG₁ : ∀ (g : G) (z : {x : M // μ x = c₁}),
      ((g • z : {x : M // μ x = c₁}) : M) = g • (z : M))
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (_ : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      ∀ A : SmoothForm I' {x : M // μ x = c₀} E 1,
        (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
          SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) →
        (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
          A.val z ![fundamentalVectorField I' ξ z] = -ξ) →
        ∀ {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
          {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
          {X : Type*} [TopologicalSpace X] [ChartedSpace K' X] [IsManifold J' ∞ X]
          (s : X → {x : M // μ x = c₀})
          (hs : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × X ↦ p.1 • s p.2),
          haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
          letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).chartedSpaceComap (H := K')
          letI : IsManifold J' ∞ (Quiver.Total (InducedCategory
              (ActionCategory G {x : M // μ x = c₀})
              fun x : X ↦ ActionCategory.objEquiv G _ (s x))) :=
            (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
              hs.isLocalHomeomorph).isManifold_chartedSpaceComap
          SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
              (mextDerivₗ J' 1 (SmoothForm.mpullback s
                (contMDiff_of_contMDiff_smul_slice hs.contMDiff) A)) ∈
            TauCeti.Quiver.invariantForms J' J'
              ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
                hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
              (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 ∧
          ∃ β : SmoothForm J' X ℝ 1, β ∈ TauCeti.Quiver.invariantForms J' J'
              ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
                hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
              (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 1 ∧
            SmoothForm.mpullback (fun x ↦ (e (s x) : M))
                (h₁.contMDiff.comp (e.contMDiff.comp
                  (contMDiff_of_contMDiff_smul_slice hs.contMDiff))) σ =
              SmoothForm.mpullback (fun x ↦ (s x : M))
                  (h₀.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ +
                SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
                  (mextDerivₗ J' 1 (SmoothForm.mpullback s
                    (contMDiff_of_contMDiff_smul_slice hs.contMDiff) A)) +
                mextDerivₗ J' 1 β := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨e, he, hΦ, hvar⟩ := h.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ hσ
    hσinv hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁ hc
  refine ⟨e, he, hΦ, fun A hAinv hA ↦ ?_⟩
  intro F' _ _ K' _ J' X _ _ _ s hs
  obtain ⟨β, hβinv, hβ, hβeq⟩ := hvar A hAinv hA
  set hs' := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  set hsrc := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hs.isLocalHomeomorph
  let := hsrc.chartedSpaceComap (H := K')
  let : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G {x : M // μ x = c₀})
      fun x : X ↦ ActionCategory.objEquiv G _ (s x))) := hsrc.isManifold_chartedSpaceComap
  -- Pull the variation on the level `L₀` back along the slices.
  have heq : SmoothForm.mpullback (fun x ↦ (e (s x) : M)) (h₁.contMDiff.comp (e.contMDiff.comp hs'))
        σ = SmoothForm.mpullback (fun x ↦ (s x : M)) (h₀.contMDiff.comp hs') σ +
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (mextDerivₗ J' 1 (SmoothForm.mpullback s hs' A)) +
        mextDerivₗ J' 1 (SmoothForm.mpullback s hs' β) := by
    simpa only [map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mapCoeff,
      Function.comp_def, ← SmoothForm.mextDerivₗ_mpullback] using
      congrArg (SmoothForm.mpullback s hs') hβeq
  -- The slice form `s^* β` of the basic form `β` is invariant.
  have hβmem := InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hs hβinv
    (fun z v j hj ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ z).1 hj
      rw [InfinitesimalAction.fundamental_apply] at hξ
      have hv : v = ![fundamentalVectorField I' ξ z] := funext fun i ↦ by
        fin_cases i
        exact hξ.symm
      rw [hv, hβ])
  -- The reduced forms of both levels are invariant forms of the presentation.
  have hω₀ := h.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul hσinv h₀.contMDiff
    hG₀ (fun z ↦ z.property) hs
  have hω₁ := h.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul hσinv
    (f := fun z ↦ (e z : M)) (h₁.contMDiff.comp e.contMDiff)
    (fun g z ↦ by simp only [he, hG₁]) (fun z ↦ (e z).property) hs
  refine ⟨?_, _, hβmem, heq⟩
  -- The curvature term is the difference of invariant forms.
  have hcurv : SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
        (mextDerivₗ J' 1 (SmoothForm.mpullback s hs' A)) =
      SmoothForm.mpullback (fun x ↦ (e (s x) : M)) (h₁.contMDiff.comp (e.contMDiff.comp hs')) σ -
        SmoothForm.mpullback (fun x ↦ (s x : M)) (h₀.contMDiff.comp hs') σ -
        mextDerivₗ J' 1 (SmoothForm.mpullback s hs' β) := by
    rw [heq]
    abel
  rw [hcurv]
  exact sub_mem (sub_mem hω₁ hω₀) (Quiver.mextDerivₗ_mem_invariantForms hβmem)

end IsMomentMap

end SmoothTwoForm

end TauCeti
