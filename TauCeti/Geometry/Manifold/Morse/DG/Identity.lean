/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.ContinuationQuasiIso
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Identity
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# DG Morse continuation maps, direct maps and cochain pullbacks along the identity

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
isomorphism. That `id_*` is the identity map of DG Morse homology is a stronger statement, proved
in `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id` over a
coefficient ring whose only unit is `1`, such as `ZMod 2`, for continuation and cell chain systems
representing fundamental classes, when the DG Morse complex with coefficients in the loop chains
is a Brown model (the hypothesis `hε` of `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`). Over
any ring it holds under a condition on the augmentations of the chains at the minima
(`IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`).
Since the only nonempty continuation space from a minimum `p` is the point `N(p, p)`, the
condition at `p` relates the augmentations of `T(p, p)` and of the chains of the Latour cells of
`p`; for chains of integral fundamental classes it says that the signs of the points they
represent are compatible.

The same holds for the cochain pullback `id^* : C^*(M; 𝓕) → C^*(M; g^* 𝓕)` of DG Morse cochain
complexes (`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`), the map from which the
Umkehr map `φ_! = D_M ∘ φ^* ∘ D_{M'}⁻¹` is built: it is a quasi-isomorphism for every DG local
system (`IsMorseSmale.quasiIso_dgMorseCochainPullbackHom_id`). Its cochain continuation cocycle is
the transpose of the continuation cocycle of the direct map, read through the reversal of loops.
The continuation cocycle of the direct map of the identity, the composite of the continuation
cocycle of the homotopy of collapse maps with the continuation cocycle along the identity, vanishes
between distinct critical points of equal index and has diagonal entries that are units of the
group ring, since both factors have these properties
(`TauCeti.ContinuationCocycle.comp_ν_eq_zero_of_nonpos` and
`TauCeti.ContinuationCocycle.comp_ν_self_of_nonpos`). Transposition keeps the vanishing, and
reversal acts on the group ring as the antipode, which keeps units
(`TauCeti.loopChainToGroupAlgebra_unop_loopChainReversal`,
`TauCeti.HopfAlgebra.isUnit_antipode_iff_of_isCocomm`). So in DG Morse cohomology `id^*` is an
isomorphism. That it is the identity map is proved, under the hypotheses of the identity law of
`id_*` above, in
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_id`.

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
* `quasiIso_dgMorseComplexDirectHom_id`: so is the direct map of the identity;
* `morseDirectCocycle_id_ν_eq_zero`: the continuation cocycle of the direct map of the identity
  vanishes between distinct critical points of equal index;
* `isUnit_loopChainToGroupAlgebra_morseDirectCocycle_id_ν_self`: its diagonal entries are units of
  the group ring when the diagonal chains of `T` have unit augmentation;
* `morseDirectCochainCocycle_id_ν_eq_zero` and
  `isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_id_ν_self`: the same two properties of
  the cochain continuation cocycle of the identity;
* `quasiIso_dgMorseCochainPullbackHom_id`: the cochain pullback along the identity is a
  quasi-isomorphism.

## Implementation notes

The continuation maps along a map `φ` take the hypothesis that `θ ∘ φ` sends the critical points
to `y₀` separately from the one for `θ`. For `φ` the identity the two say the same thing, since
`ContinuousMap.id M x` unfolds to `x`, so the statements here take the one hypothesis `hθ` and pass
it in both places. That unfolding is beyond the transparency at which `rw` matches the hypothesis
arguments, so the proofs rewrite with the general lemmas instantiated at `hθ₀ := hθ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5, 6, 9 and 10.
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

/-! ### The cochain pullback along the identity -/

section CochainPullback

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] {Y₀ : Type*} [TopologicalSpace Y₀]
  {θ₀ : C(M, Y₀)} {x₀ : Y₀} (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y))
  (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))

omit [Countable ι] in
/-- The continuation cocycle of the homotopy of collapse maps in the direct map of the identity
vanishes between distinct critical points of equal index. -/
private theorem barraudCorneaCollapseCocycle_id_ν_eq_zero (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = manifoldMorseIndex 𝓘(ℝ, E) f y) (hne : x ≠ y) :
    (hX.barraudCorneaCollapseCocycle (θ₁ := θ.comp (ContinuousMap.id M)) hf hdense₀
      (comp_apply_criticalPoints_eq hθ₀ g hg) hθ hc₀ H Tm).ν x y = 0 :=
  hX.barraudCorneaCollapseCocycle_ν_eq_zero_of_le hf hdense₀ _ hθ hc₀ H h Tm
    (by exact_mod_cast hxy.le) hne

/-- **The continuation cocycle of the direct map of the identity vanishes between distinct critical
points of equal index.** It is the composite of the continuation cocycle of the homotopy of
collapse maps with the continuation cocycle along the identity, and both vanish there. -/
theorem morseDirectCocycle_id_ν_eq_zero {p r : criticalPoints 𝓘(ℝ, E) f}
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r) (hne : p ≠ r) :
    (hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g
      hg H Tm T).ν p r = 0 := by
  rw [morseDirectCocycle_def (hθφ := hθ)]
  exact ContinuationCocycle.comp_ν_eq_zero_of_nonpos
    (fun _ hn ↦ cubicalChainGrading_eq_bot _ R hn) _ _
    (h.barraudCorneaCollapseCocycle_id_ν_eq_zero hf hc₀ hdense₀ hθ hθ₀ g hg H Tm)
    (fun x y hxy hxy' ↦ h.morseContinuationCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T
      hxy' (by exact_mod_cast hxy.le))
    (by exact_mod_cast hpr) hne

/-- **The diagonal of the continuation cocycle of the direct map of the identity is a unit in the
group ring.** Its entry at `p` is the product of the diagonal entries at `p` of the continuation
cocycle of the homotopy of collapse maps, the class of a loop, and of the continuation cocycle
along the identity, a unit when the diagonal chain `T(p, p)` has unit augmentation. -/
theorem isUnit_loopChainToGroupAlgebra_morseDirectCocycle_id_ν_self (p : criticalPoints 𝓘(ℝ, E) f)
    (hT : IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0))) :
    IsUnit (loopChainToGroupAlgebra Y y₀ R
      ((hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g
        hg H Tm T).ν p p)) := by
  rw [morseDirectCocycle_def (hθφ := hθ), ContinuationCocycle.comp_ν_self_of_nonpos
    (fun _ hn ↦ cubicalChainGrading_eq_bot _ R hn) _ _
    (h.barraudCorneaCollapseCocycle_id_ν_eq_zero hf hc₀ hdense₀ hθ hθ₀ g hg H Tm) p, map_mul]
  refine IsUnit.mul ?_ (h.isUnit_loopChainToGroupAlgebra_morseContinuationCocycle_id_ν_self hf hc₀
    hc₁ hdense₀ hdense₁ hθ T p hT)
  -- The collapse map of the identity is `θ ∘ id`, which `hθ` covers only after unfolding, so the
  -- diagonal of the collapse cocycle is computed by elaborating the lemma at `hθ₁ := hθ`.
  have e := hX.loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self hf hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθ hc₀ H Tm p
  exact (congrArg IsUnit e).mpr ((Group.isUnit _).map (MonoidAlgebra.of R _))

/-- **The cochain continuation cocycle of the identity is triangular.** Its entries between distinct
critical points of equal index vanish, like those of the direct cocycle of which it is the
transpose (`morseDirectCocycle_id_ν_eq_zero`). -/
theorem morseDirectCochainCocycle_id_ν_eq_zero {z x : criticalPoints 𝓘(ℝ, E) f}
    (hzx : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f x) (hne : z ≠ x) :
    (hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
      hθ g hg H Tm T).ν z x = 0 := by
  rw [morseDirectCochainCocycle_ν (hθφ := hθ)]
  simp [h.morseDirectCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm hzx.symm
    hne.symm]

/-- **The diagonal of the cochain continuation cocycle of the identity is a unit in the group
ring**, when the diagonal chains of `T` have unit augmentation: it is the diagonal of the direct
cocycle, read through the reversal of loops, which acts on the group ring as the antipode. -/
theorem isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_id_ν_self
    (x : criticalPoints 𝓘(ℝ, E) f)
    (hT : IsUnit (NormalizedCubicalChain.augment _ R (T.chain x x 0))) :
    IsUnit (loopChainToGroupAlgebra Y y₀ R
      ((hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθ hθ g hg H Tm T).ν x x)) := by
  rw [morseDirectCochainCocycle_ν (hθφ := hθ)]
  simpa using h.isUnit_loopChainToGroupAlgebra_morseDirectCocycle_id_ν_self hf hc₀ hc₁ hdense₀
    hdense₁ hθ T hθ₀ g hg H Tm x hT

/-- **The cochain pullback along the identity is a quasi-isomorphism.** For a continuation chain
system `T` on the continuation spaces along the identity whose diagonal chains have unit
augmentation, the cochain pullback `id^* : C^*(M; 𝓕) → C^*(M; g^* 𝓕)` of DG Morse cochain
complexes along the identity of `M`, for any based map `g` and homotopy `H` from `g ∘ θ₀` to `θ`
comparing the collapse maps, is a quasi-isomorphism for every DG local system `𝓕` on `(Y, y₀)`: in
DG Morse cohomology, `id^*` is an isomorphism. Its cochain continuation cocycle is the transpose of
that of the direct map, read through the reversal of loops, which keeps the vanishing between
distinct critical points of equal index, and keeps the diagonal entries units of the group ring
because reversal acts there as the antipode. -/
theorem quasiIso_dgMorseCochainPullbackHom_id
    (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ hθ g hg H Tm T 𝓕) := by
  have hν : QuasiIso ((hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T).continuationHom 𝓕.isDGRightModule) := by
    exact ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
      (fun z x hzx hne ↦ h.morseDirectCochainCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T
        hθ₀ g hg H Tm (by omega) hne)
      (fun x ↦ h.isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_id_ν_self hf hc₀ hc₁
        hdense₀ hdense₁ hθ T hθ₀ g hg H Tm x (hT x)) 𝓕.isDGRightModule
  rw [dgMorseCochainPullbackHom_def (hθφ := hθ)]
  -- The identification of the pulled-back coefficients is an isomorphism. Naming it lets instance
  -- search find `IsIso` of its inverse in its own category.
  exact quasiIso_comp (hφ := hν) (hφ' := quasiIso_of_isIso ((hX.barraudCorneaCochainCocycle hf
    hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv) _ _

end CochainPullback

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
