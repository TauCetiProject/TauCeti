/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.ContinuationQuasiIso
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Identity

/-!
# DG Morse continuation and direct maps along the identity

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, recorded on families of levels `c₀` and `c₁`, and let `θ : M → Y` send every
critical point to `y₀`. A continuation chain system `T` on the continuation spaces along the
identity of `M`, from a twisting chain system `S₀` on the trajectory spaces of `X` recorded on `c₀`
to a twisting chain system `S₁` on those recorded on `c₁`, gives the
continuation cocycle along the identity (`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`)
and the continuation map `𝓕 ⊗ ⟨Crit f⟩ ⟶ 𝓕 ⊗ ⟨Crit f⟩` of DG Morse complexes with coefficients in
any DG local system `𝓕` on `(Y, y₀)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`). Preceded by the comparison of
collapse maps, it is the direct map of the identity
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`).

The continuation spaces along the identity are those of the identity matrix: empty between
distinct critical points `p`, `r` with `ind p ≤ ind r`, and a single constant configuration from
`p` to itself (`IsMorseSmale.morseContinuationSpace_id_eq_empty` and
`IsMorseSmale.morseContinuationSpace_id_self_eq_singleton` in
`TauCeti.IsAdaptedPseudoGradient`). So the continuation cocycle vanishes between distinct critical
points of equal index, and its diagonal entry at `p` is the `0`-chain `T(p, p)` of a point pushed
into the Moore loops at `y₀`. Read in the group ring `R[π₁(Y, y₀)]`, that entry is the
augmentation of `T(p, p)` times the class of a loop, a unit when the augmentation is a unit. A
fundamental chain of the point `N(p, p)` has this property: it represents a generator of
`H₀(pt; R) ≅ R`, which the augmentation identifies with a unit of `R`. The augmentation of the
diagonal chains is the only datum of `T` the argument uses.

Under that hypothesis the continuation map along the identity is a quasi-isomorphism for every DG
local system, by the criterion for continuation cocycles with unit diagonal
(`TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra`), and so
is the direct map of the identity. This is the identity law of the direct maps `φ_*` of Barraud,
Damian, Humilière and Oancea at the level of isomorphism classes: in DG Morse homology, `id_*` is an
isomorphism. That `id_*` is the identity map of DG Morse homology is a stronger statement, which
compares `T` with the identity cocycle through a parametrized chain system; it is not proved here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseContinuationCocycle_id_ν_eq_zero`: the continuation cocycle along the identity vanishes
  from `p` to `r ≠ p` when `ind p ≤ ind r`;
* `loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self`: its diagonal entry at `p`, read
  in the group ring, is the augmentation of `T(p, p)` times the class of a loop;
* `isUnit_loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self`: so the diagonal entries are
  units of the group ring when the diagonal chains have unit augmentation;
* `quasiIso_dgMorseComplexContinuationHom_id`: the continuation map along the identity is a
  quasi-isomorphism;
* `quasiIso_dgMorseComplexDirectHom_id`: so is the direct map of the identity.

## Implementation notes

The continuation maps along a map `φ` take the hypothesis that `θ ∘ φ` sends the critical points
to `y₀` separately from the one for `θ`. For `φ` the identity the two say the same thing, since
`ContinuousMap.id M x` unfolds to `x`, so the statements here take the one hypothesis `hθ` and pass
it in both places. That unfolding is beyond the transparency at which `rw` matches the hypothesis
arguments, so the proofs rewrite with the general lemmas instantiated at `hθ₀ := hθ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5, 6 and 10.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4, Exercise 1.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c₀ c₁ : ι → ℝ} (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₀ i ≠ f x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc₀ x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc₁ x y z) S₀ S₁)

include h

/-- **The continuation cocycle along the identity is upper triangular.** Its entry from a critical
point `p` to a critical point `r ≠ p` with `ind p ≤ ind r` vanishes, since the continuation space
along the identity from `p` to `r` is empty. -/
theorem morseContinuationCocycle_id_ν_eq_zero {p r : criticalPoints 𝓘(ℝ, E) f} (hpr : p ≠ r)
    (hle : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r) :
    (hX.morseContinuationCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ
      hθ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) T).ν p r = 0 := by
  have : IsEmpty (hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p r) :=
    isEmpty_coe_sort.2 (h.morseContinuationSpace_id_eq_empty hf (Subtype.coe_ne_coe.2 hpr) hle)
  rw [morseContinuationCocycle_ν (hθ₀ := hθ), Subsingleton.elim (T.chain p r) 0, map_zero]

/-- **The diagonal of the continuation cocycle along the identity.** The continuation space along
the identity from `p` to itself is a single point `u`, so the diagonal entry at `p` is the
`0`-chain `T(p, p)` pushed to the point chain of the Moore loop at `y₀` that `u` evaluates to. In
the group ring `R[π₁(Y, y₀)]` it is the augmentation of `T(p, p)` times the class of that loop. -/
theorem loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self
    (p : criticalPoints 𝓘(ℝ, E) f)
    (u : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p p) :
    loopChainToGroupAlgebra Y y₀ R
        ((hX.morseContinuationCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ
          hθ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) T).ν p p) =
      algebraMap R _ (NormalizedCubicalChain.augment _ R (T.chain p p 0)) *
        MonoidAlgebra.of R _ (MooreLoopSpace.fundamentalGroupHom y₀
          (hX.morseContinuationEvaluation (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁
            hθ hθ p p u)) := by
  -- The continuation space from `p` to itself is a single point, on which the evaluation into
  -- Moore loops is constant.
  have hs : (hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p p).Subsingleton := by
    rw [h.morseContinuationSpace_id_self_eq_singleton hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)]
    exact subsingleton_singleton
  have he : hX.morseContinuationEvaluation (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁
      hθ hθ p p = ContinuousMap.const _ (hX.morseContinuationEvaluation (ContinuousMap.id M) hX h h
        hf hf hc₀ hc₁ hdense₀ hdense₁ hθ hθ p p u) :=
    ContinuousMap.ext fun u' ↦ congrArg _ (Subtype.ext (hs u'.property u.property))
  -- The chain of the diagonal has degree `0`, so it is the image of its `0`-dimensional part.
  have hmem : T.chain p p ∈ cubicalChainGrading _ R (-((0 : ℕ) : ℤ)) := by
    simpa using T.mem_graded p p
  rw [morseContinuationCocycle_ν (hθ₀ := hθ)]
  conv_lhs => rw [← cubicalChainLof_apply_self_of_mem hmem]
  -- Pushed along the constant evaluation, it is the augmentation times the point chain of the
  -- loop, which the group ring reads as that multiple of the loop's class.
  rw [he, cubicalChainSumMap_lof, NormalizedCubicalChain.map_const_zero]
  simp [loopChainToGroupAlgebra_lof_zero, loopZeroChainToGroupAlgebra_ofCube, Algebra.smul_def,
    MonoidAlgebra.of_apply]

/-- **The diagonal of the continuation cocycle along the identity is a unit in the group ring.**
By `IsMorseSmale.loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self`, the diagonal entry
at `p`, read in the group ring `R[π₁(Y, y₀)]`, is the augmentation of `T(p, p)` times the class of
a loop, a unit when the augmentation is a unit. -/
theorem isUnit_loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self
    (p : criticalPoints 𝓘(ℝ, E) f)
    (hT : IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0))) :
    IsUnit (loopChainToGroupAlgebra Y y₀ R
      ((hX.morseContinuationCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ
        hθ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) T).ν p p)) := by
  rw [h.loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self hf hc₀ hc₁ hdense₀ hdense₁ hθ
    T p ⟨_, (eq_singleton_iff_unique_mem.1 (h.morseContinuationSpace_id_self_eq_singleton hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property))).1⟩]
  exact (hT.map _).mul ((Group.isUnit _).map _)

/-- **The continuation map along the identity is a quasi-isomorphism.** For a continuation chain
system `T` on the continuation spaces along the identity whose diagonal chains have unit
augmentation, as fundamental chains of the points `N(p, p)` do, the continuation map of DG Morse
complexes along the identity is a quasi-isomorphism for every DG local system `𝓕` on `(Y, y₀)`. -/
theorem quasiIso_dgMorseComplexContinuationHom_id
    (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexContinuationHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
      hdense₁ hθ hθ T 𝓕) := by
  rw [dgMorseComplexContinuationHom_def (hθ₀ := hθ)]
  exact ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
    (fun p r hpr hne ↦ h.morseContinuationCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ
      T hne (Int.ofNat_le.1 hpr.le))
    (fun p ↦ h.isUnit_loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self hf hc₀ hc₁ hdense₀
      hdense₁ hθ T p (hT p)) 𝓕.isDGRightModule

/-- **The direct map of the identity is a quasi-isomorphism.** For a continuation chain system `T`
on the continuation spaces along the identity whose diagonal chains have unit augmentation, the
direct map of DG Morse complexes along the identity of `M`, for any based map `g` and homotopy `H`
from `g ∘ θ₀` to `θ` comparing the collapse maps, is a quasi-isomorphism for every DG local system
`𝓕` on `(Y, y₀)`: in DG Morse homology, `id_*` is an isomorphism. -/
theorem quasiIso_dgMorseComplexDirectHom_id [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
    (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
    (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
    (Tm : S₀.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))
    (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexDirectHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθ hθ g hg H Tm T 𝓕) :=
  (hX.quasiIso_dgMorseComplexDirectHom_iff (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθ hθ g hg H Tm T 𝓕).2
    (h.quasiIso_dgMorseComplexContinuationHom_id hf hc₀ hc₁ hdense₀ hdense₁ hθ T hT 𝓕)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
