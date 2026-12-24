/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.Map
public import TauCeti.Geometry.Manifold.Morse.DG.Identity
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# The DG Morse cochain pullback of sublevel pairs

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds, `f₀` and `f₁` Morse
functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients, and `a`, `b` real numbers such
that `φ` maps the sublevel `{f₀ ≤ a}` into the sublevel `{f₁ ≤ b}`. For regular values these are
compact manifolds with boundary, and `φ` is a map of pairs `(M, {f₀ ≤ a}) → (M', {f₁ ≤ b})`. This
file shows that the DG Morse cochain pullback
`φ^* : C^*(M'; 𝓕) → C^*(M; g^* 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`)
is a map of these pairs: it restricts to the cochains relative to the sublevels and descends to the
cochains of the sublevels, compatibly with the short exact sequences of the pairs.

**Levels.** A configuration of the continuation space from a critical point `p` of `f₀` to a
critical point `r` of `f₁` passes through a point `m` with `f₀ m ≤ f₀ p` and `f₁ r ≤ f₁ (φ m)`
(`TauCeti.IsAdaptedPseudoGradient.exists_apply_le_and_le_apply_of_mem_morseContinuationSpace`). So
if `f₀ p ≤ a` and `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, then `f₁ r ≤ b`: the continuation space from
`p` to a critical point above `b` is empty, and the entry of the continuation cocycle along `φ`
vanishes there (`morseContinuationCocycle_ν_eq_zero_of_mapsTo`). The continuation cocycle of a
homotopy of collapse maps does not raise `f₀`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCollapseCocycle_ν_eq_zero_of_value_le`), so the
same holds for the continuation cocycle of the direct map
(`morseDirectCocycle_ν_eq_zero_of_mapsTo`) and for its transpose, the cochain continuation cocycle
(`morseDirectCochainCocycle_ν_eq_zero_of_mapsTo`).
These vanishing lemmas are stated beside the cocycles they concern, in
`TauCeti.Geometry.Manifold.Morse.DG.Continuation`, `TauCeti.Geometry.Manifold.Morse.DG.DirectMap`
and `TauCeti.Geometry.Manifold.Morse.DG.Cochain`.

**The pullbacks of pairs.** On the cochain side the critical points above a level span the strict
superlevel DG Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`), the cochains relative to
the sublevel, and those at or below it the sublevel DG Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`), the cochains of the sublevel.
The cochain continuation cocycle never runs from the critical points of `f₁` above `b` to the
critical points of `f₀` at or below `a`, so it restricts to both. With the identification of the
pulled-back coefficients, matched on the restrictions by
`TauCeti.TwistingCocycle.restrict_map`, this gives

* the **relative cochain pullback**
  `C^*(M', {f₁ ≤ b}; 𝓕) → C^*(M, {f₀ ≤ a}; g^* 𝓕)`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainPullbackHom`);
* the **cochain pullback of the sublevels** `C^*({f₁ ≤ b}; 𝓕) → C^*({f₀ ≤ a}; g^* 𝓕)`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainPullbackHom`).

They commute with the inclusion of the relative cochains
(`dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom`) and with the
restriction to the sublevel
(`dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom`), so the
three pullbacks form a morphism of the short exact sequences of the two pairs
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplexPullbackHom`). Through
`HomologicalComplex.HomologySequence.δ_naturality` they therefore commute with the connecting maps
of the cohomology long exact sequences of the pairs
(`δ_comp_homologyMap_dgMorseStrictSuperlevelCochainPullbackHom`).

On the underlying functions both pullbacks are given by the formula for the cochain pullback of `φ`,
with the sum restricted to the critical points of `f₁` on the given side of `b`
(`twistedCochainComplexXEquiv_dgMorseStrictSuperlevelCochainPullbackHom_f`,
`twistedCochainComplexXEquiv_dgMorseSublevelCochainPullbackHom_f`). Along the identity of `M`, with
`a = b`, they are quasi-isomorphisms like the cochain pullback itself, provided the diagonal chains
of the continuation chain system have unit augmentation at the critical points above `a`, for the
relative cochain pullback
(`IsMorseSmale.quasiIso_dgMorseStrictSuperlevelCochainPullbackHom_id`), and at those at or below
`a`, for the cochain pullback of the sublevels
(`IsMorseSmale.quasiIso_dgMorseSublevelCochainPullbackHom_id`).

Conjugated by the Poincaré–Lefschetz dualities of
`TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Lefschetz`, these pullbacks of pairs become
the Umkehr maps of sublevel pairs, in `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Sublevel`.

The lemmas named without namespace above are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSuperlevelCochainPullbackHom`: the cochain pullback relative to the sublevels.
* `dgMorseSublevelCochainPullbackHom`: the cochain pullback of the sublevels.
* `dgMorseStrictSuperlevelCochainShortComplexPullbackHom`: the morphism of the short exact
  sequences of the two pairs.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom`,
  `dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom`: the
  pullbacks of pairs commute with the inclusions and the projections.
* `δ_comp_homologyMap_dgMorseStrictSuperlevelCochainPullbackHom`: they commute with the connecting
  maps of the cohomology long exact sequences of the pairs.
* `twistedCochainComplexXEquiv_dgMorseStrictSuperlevelCochainPullbackHom_f`,
  `twistedCochainComplexXEquiv_dgMorseSublevelCochainPullbackHom_f`: the pullbacks of pairs on the
  underlying functions.
* `IsMorseSmale.quasiIso_dgMorseStrictSuperlevelCochainPullbackHom_id`,
  `IsMorseSmale.quasiIso_dgMorseSublevelCochainPullbackHom_id`: along the identity, with equal
  levels, they are quasi-isomorphisms when the diagonal continuation chains at the corresponding
  critical points have unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 6 and 9 (continuation maps and cochain pullbacks).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The cochain pullback of sublevel pairs -/

section Pullback

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-- **The cochain pullback relative to the sublevels.** If `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`,
the cochain pullback restricts to the strict superlevel DG Morse cochain complexes, the cochains
relative to the sublevels:
`C^*(M', {f₁ ≤ b}; 𝓕) → C^*(M, {f₀ ≤ a}; g^* 𝓕)`. It is the continuation map of the restriction of
the cochain continuation cocycle to the critical points above `b` and above `a`, followed by the
identification of the pulled-back coefficients. -/
def dgMorseStrictSuperlevelCochainPullbackHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₁.dgMorseStrictSuperlevelCochainComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 ⟶
      hX₀.dgMorseStrictSuperlevelCochainComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) :=
  ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).restrictSubcomplex {z | b < f₁ z}
      (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₁ hdense₁ hθ hc₁ S₁ b)
      {x | a < f₀ x}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero
        (loopChainMap R g hg)
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))).continuationHom
      𝓕.isDGRightModule ≫
    (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map (loopChainMap R g hg)
        {x | a < f₀ x} _)).continuationHom 𝓕.isDGRightModule ≫
    (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | a < f₀ x}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀
          a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv

/-- **The cochain pullback of the sublevels.** If `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, the cochain
pullback descends to the sublevel DG Morse cochain complexes, the cochains of the sublevels:
`C^*({f₁ ≤ b}; 𝓕) → C^*({f₀ ≤ a}; g^* 𝓕)`. It is the continuation map of the restriction of the
cochain continuation cocycle to the critical points at or below `b` and at or below `a`, followed
by the identification of the pulled-back coefficients. -/
def dgMorseSublevelCochainPullbackHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₁.dgMorseSublevelCochainComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 ⟶
      hX₀.dgMorseSublevelCochainComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) :=
  ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).restrictQuotient {z | f₁ z ≤ b}
      (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₁ hdense₁ hθ hc₁ S₁ b)
      {x | f₀ x ≤ a}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero'
        (loopChainMap R g hg)
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)).continuationHom
      𝓕.isDGRightModule ≫
    (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map (loopChainMap R g hg)
        {x | f₀ x ≤ a} _)).continuationHom 𝓕.isDGRightModule ≫
    (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | f₀ x ≤ a}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero'
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀
          a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv

/-- The cochain pullback relative to the sublevels is the continuation map of the restriction of the
cochain continuation cocycle to the critical points above `b` and above `a`, followed by the
identification of the pulled-back coefficients. -/
theorem dgMorseStrictSuperlevelCochainPullbackHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕 =
      ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T).restrictSubcomplex {z | b < f₁ z}
          (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₁ hdense₁ hθ hc₁ S₁ b)
          {x | a < f₀ x}
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero
            (loopChainMap R g hg)
            (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a))
          (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁
            hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))).continuationHom
          𝓕.isDGRightModule ≫
        (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map
            (loopChainMap R g hg) {x | a < f₀ x} _)).continuationHom 𝓕.isDGRightModule ≫
        (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | a < f₀ x}
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero
            (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀
              a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv :=
  (rfl)

/-- The cochain pullback of the sublevels is the continuation map of the restriction of the cochain
continuation cocycle to the critical points at or below `b` and at or below `a`, followed by the
identification of the pulled-back coefficients. -/
theorem dgMorseSublevelCochainPullbackHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hφ 𝓕 =
      ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T).restrictQuotient {z | f₁ z ≤ b}
          (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₁ hdense₁ hθ hc₁ S₁ b)
          {x | f₀ x ≤ a}
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero'
            (loopChainMap R g hg)
            (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a))
          (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁
            hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)).continuationHom
          𝓕.isDGRightModule ≫
        (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map
            (loopChainMap R g hg) {x | f₀ x ≤ a} _)).continuationHom 𝓕.isDGRightModule ≫
        (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | f₀ x ≤ a}
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero'
            (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀
              a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv :=
  (rfl)

/-- **The relative cochain pullback on the underlying functions**: it sends a function `u` on the
critical points of `f₁` above `b` to the function on the critical points of `f₀` above `a` whose
value at `x` is `Σ_z u z · νᵀ z x`, the sum over the critical points `z` above `b` of the right
action of the entries of the cochain continuation cocycle `νᵀ`, read in the pulled-back
coefficients. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSuperlevelCochainPullbackHom_f
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (u : (hX₁.dgMorseStrictSuperlevelCochainComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).X n) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule n
        (((hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).f n).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x} → (DGLocalSystem.pullback R g hg).obj 𝓕) =
      fun x : {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x} ↦
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
        (∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z},
          MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z x) •
          (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n u :
            {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z} → 𝓕) z) := by
  rw [dgMorseStrictSuperlevelCochainPullbackHom_def]
  -- The strict superlevel complexes unfold to twisted complexes only at default transparency, so
  -- the components of the three factors are composed as terms.
  refine (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | a < f₀ x}
    ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero
      (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀
        a))).twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f
          (loopChainMap R g hg) 𝓕 n _).trans ?_
  funext x
  refine congrArg _ ((congrFun (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule n
    _) x).trans ?_)
  rw [ContinuationCocycle.ofEq_ν, continuationMap_kronecker, LinearMap.id_apply]
  refine (congrFun (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule n u) x).trans ?_
  simp only [continuationMap_apply, ContinuationCocycle.restrictSubcomplex_ν]

/-- **The cochain pullback of the sublevels on the underlying functions**: it sends a function `u`
on the critical points of `f₁` at or below `b` to the function on the critical points of `f₀` at or
below `a` whose value at `x` is `Σ_z u z · νᵀ z x`, the sum over the critical points `z` at or below
`b` of the right action of the entries of the cochain continuation cocycle `νᵀ`, read in the
pulled-back coefficients. -/
theorem twistedCochainComplexXEquiv_dgMorseSublevelCochainPullbackHom_f
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (u : (hX₁.dgMorseSublevelCochainComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).X n) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule n
        (((hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕).f n).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a} → (DGLocalSystem.pullback R g hg).obj 𝓕) =
      fun x : {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a} ↦
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
        (∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b},
          MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z x) •
          (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n u :
            {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b} → 𝓕) z) := by
  rw [dgMorseSublevelCochainPullbackHom_def]
  -- As for the relative pullback, the components of the three factors are composed as terms.
  refine (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | f₀ x ≤ a}
    ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero'
      (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀
        a))).twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f
          (loopChainMap R g hg) 𝓕 n _).trans ?_
  funext x
  refine congrArg _ ((congrFun (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule n
    _) x).trans ?_)
  rw [ContinuationCocycle.ofEq_ν, continuationMap_kronecker, LinearMap.id_apply]
  refine (congrFun (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule n u) x).trans ?_
  simp only [continuationMap_apply, ContinuationCocycle.restrictQuotient_ν]

variable [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]

open ContinuationCocycle in
/-- **The relative cochain pullback is the restriction of the cochain pullback**: the inclusion of
the cochains of `M'` relative to `{f₁ ≤ b}` followed by the cochain pullback is the relative cochain
pullback followed by the inclusion of the cochains of `M` relative to `{f₀ ≤ a}`. -/
@[reassoc]
theorem dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.dgMorseStrictSuperlevelCochainShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).f ≫
        hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕 =
      hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T hφ 𝓕 ≫
        (hX₀.dgMorseStrictSuperlevelCochainShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).f := by
  rw [dgMorseStrictSuperlevelCochainShortComplex_f, dgMorseStrictSuperlevelCochainShortComplex_f,
    dgMorseCochainPullbackHom_def, dgMorseStrictSuperlevelCochainPullbackHom_def]
  refine (ContinuationCocycle.ofRestrict_continuationHom_comp_assoc (loopChain_isDGAlgebra Y y₀ R)
    (S := {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z})
    (S' := {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x})
    (hS' := (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero
      (loopChainMap R g hg)
      (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a))
    (hν := fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))
    (hM := 𝓕.isDGRightModule) ..).trans ?_
  have h := ofRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (loopChainMap R g hg) (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀) 𝓕
    {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x}
    (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a)
  -- `h` matches the goal only up to unfolding of its implicit arguments (the coefficient module
  -- structures of `𝓕`), so `rw` does not find it syntactically.
  erw [h]
  exact ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

open ContinuationCocycle in
/-- **The cochain pullback of the sublevels is induced by the cochain pullback**: the cochain
pullback followed by the restriction to `{f₀ ≤ a}` is the restriction to `{f₁ ≤ b}` followed by the
cochain pullback of the sublevels. -/
@[reassoc]
theorem dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.dgMorseStrictSuperlevelCochainShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).g ≫
        hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hφ 𝓕 =
      hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 ≫
        (hX₀.dgMorseStrictSuperlevelCochainShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).g := by
  rw [dgMorseStrictSuperlevelCochainShortComplex_g, dgMorseStrictSuperlevelCochainShortComplex_g,
    dgMorseCochainPullbackHom_def, dgMorseSublevelCochainPullbackHom_def]
  refine (ContinuationCocycle.toRestrict_continuationHom_comp_assoc (loopChain_isDGAlgebra Y y₀ R)
    (T := {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b})
    (T' := {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a})
    (hT' :=
      (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero'
        (loopChainMap R g hg)
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a))
    (hν := fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)
    (hM := 𝓕.isDGRightModule) ..).trans ?_
  have h := toRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (loopChainMap R g hg) (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀) 𝓕
    {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a}
    (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a)
  -- `h` matches the goal only up to unfolding of its implicit arguments (the coefficient module
  -- structures of `𝓕`), so `rw` does not find it syntactically.
  erw [h]
  exact (Category.assoc _ _ _).symm

/-- **The cochain pullback of a map of sublevel pairs** as a morphism of the short exact sequences
`0 → C^*(M, {f ≤ ·}) → C^*(M) → C^*({f ≤ ·}) → 0` of the two pairs: the relative cochain pullback,
the cochain pullback and the cochain pullback of the sublevels. -/
def dgMorseStrictSuperlevelCochainShortComplexPullbackHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₁.dgMorseStrictSuperlevelCochainShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 ⟶
      hX₀.dgMorseStrictSuperlevelCochainShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) where
  τ₁ := hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T hφ 𝓕
  τ₂ := hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
    Tm T 𝓕
  τ₃ := hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
    g hg H Tm T hφ 𝓕
  comm₁₂ := (hX₀.dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom φ hX₁
    h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm
  comm₂₃ := (hX₀.dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplexPullbackHom_τ₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSuperlevelCochainShortComplexPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).τ₁ =
      hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplexPullbackHom_τ₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSuperlevelCochainShortComplexPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).τ₂ =
      hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplexPullbackHom_τ₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSuperlevelCochainShortComplexPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).τ₃ =
      hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hφ 𝓕 :=
  (rfl)

/-- **The pullbacks of pairs commute with the connecting maps**: the connecting map
`H^i({f₁ ≤ b}; 𝓕) → H^{i+1}(M', {f₁ ≤ b}; 𝓕)` of the pair `(M', {f₁ ≤ b})` followed by the relative
cochain pullback in cohomology is the cochain pullback of the sublevels followed by the connecting
map of the pair `(M, {f₀ ≤ a})`. -/
@[reassoc]
theorem δ_comp_homologyMap_dgMorseStrictSuperlevelCochainPullbackHom (𝓕 : DGLocalSystem Y y₀ R)
    (i j : ℤ) (hij : i + 1 = j) :
    (hX₁.dgMorseStrictSuperlevelCochainShortComplex_shortExact hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).δ i j
        hij ≫
      HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) j =
      HomologicalComplex.homologyMap
          (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
            hθ g hg H Tm T hφ 𝓕) i ≫
        (hX₀.dgMorseStrictSuperlevelCochainShortComplex_shortExact hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (hX₀.dgMorseStrictSuperlevelCochainShortComplexPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) _ _ i j hij

end Pullback

/-! ### The cochain pullbacks of pairs along the identity -/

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
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc₀ x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc₁ x y z) S₀ S₁)
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))
  {a : ℝ}

/-- **The relative cochain pullback along the identity is a quasi-isomorphism.** For a continuation
chain system `T` on the continuation spaces along the identity of `M` whose diagonal chains at the
critical points above `a` have unit augmentation, the relative cochain pullback
`id^* : C^*(M, {f ≤ a}; 𝓕) → C^*(M, {f ≤ a}; g^* 𝓕)`, for any based map `g` and homotopy `H` from
`g ∘ θ₀` to `θ` comparing the collapse maps, is a quasi-isomorphism for every DG local system `𝓕`
on `(Y, y₀)`. The restriction of the cochain continuation cocycle keeps the vanishing between
distinct critical points of equal index and the units on the diagonal. -/
theorem quasiIso_dgMorseStrictSuperlevelCochainPullbackHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, a < f p →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseStrictSuperlevelCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have hν : QuasiIso (((hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T).restrictSubcomplex {z | a < f z}
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense₁ hθ hc₁ S₁ a)
        {x | a < f x}
        ((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero
          (loopChainMap R g hg)
          (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense₀ hθ₀ hc₀ S₀ a))
        (fun _ _ hz hx ↦ hX.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo (ContinuousMap.id M) hX h
          h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (mapsTo_id _) hz
          (not_lt.1 hx))).continuationHom
          𝓕.isDGRightModule) :=
    ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
      (fun (z x : {x : criticalPoints 𝓘(ℝ, E) f | a < f x}) hzx hne ↦
        (ContinuationCocycle.restrictSubcomplex_ν ..).trans
          (h.morseDirectCochainCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm
            (by omega) (Subtype.coe_injective.ne hne)))
      (fun (x : {x : criticalPoints 𝓘(ℝ, E) f | a < f x}) ↦ by
        rw [ContinuationCocycle.restrictSubcomplex_ν]
        exact h.isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_id_ν_self hf hc₀ hc₁
          hdense₀ hdense₁ hθ T hθ₀ g hg H Tm x (hT x x.property)) 𝓕.isDGRightModule
  rw [dgMorseStrictSuperlevelCochainPullbackHom_def (hθφ := hθ) (hφ := mapsTo_id _)]
  -- The two identifications of the coefficients are isomorphisms. Naming the second lets instance
  -- search find `IsIso` of its inverse in its own category.
  have := quasiIso_of_isIso (((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀ S₀).restrict
    {x | a < f x} ((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀
      S₀).mul_eq_zero_of_forall_eq_zero (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf
        hdense₀ hθ₀ hc₀ S₀ a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg)
          𝓕).inv
  exact quasiIso_comp (hφ := hν) (hφ' := quasiIso_comp (hφ' := this) _ _) _ _

/-- **The cochain pullback of the sublevels along the identity is a quasi-isomorphism.** For a
continuation chain system `T` on the continuation spaces along the identity of `M` whose diagonal
chains at the critical points at or below `a` have unit augmentation, the cochain pullback of the
sublevels `id^* : C^*({f ≤ a}; 𝓕) → C^*({f ≤ a}; g^* 𝓕)`, for any based map `g` and homotopy `H`
from `g ∘ θ₀` to `θ` comparing the collapse maps, is a quasi-isomorphism for every DG local system
`𝓕` on `(Y, y₀)`. -/
theorem quasiIso_dgMorseSublevelCochainPullbackHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, f p ≤ a →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseSublevelCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have hν : QuasiIso (((hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T).restrictQuotient {z | f z ≤ a}
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense₁ hθ hc₁ S₁ a)
        {x | f x ≤ a}
        ((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero'
          (loopChainMap R g hg)
          (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense₀ hθ₀ hc₀ S₀ a))
        (fun _ _ hz hx ↦ hX.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo (ContinuousMap.id M) hX h
          h hf hf hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (mapsTo_id _)
          (not_le.1 hz) hx)).continuationHom
          𝓕.isDGRightModule) :=
    ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
      (fun (z x : {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a}) hzx hne ↦
        (ContinuationCocycle.restrictQuotient_ν ..).trans
          (h.morseDirectCochainCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm
            (by omega) (Subtype.coe_injective.ne hne)))
      (fun (x : {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a}) ↦ by
        rw [ContinuationCocycle.restrictQuotient_ν]
        exact h.isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_id_ν_self hf hc₀ hc₁
          hdense₀ hdense₁ hθ T hθ₀ g hg H Tm x (hT x x.property)) 𝓕.isDGRightModule
  rw [dgMorseSublevelCochainPullbackHom_def (hθφ := hθ) (hφ := mapsTo_id _)]
  -- The two identifications of the coefficients are isomorphisms. Naming the second lets instance
  -- search find `IsIso` of its inverse in its own category.
  have := quasiIso_of_isIso (((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀ S₀).restrict
    {x | f x ≤ a} ((hX.barraudCorneaCochainCocycle hf hdense₀ hθ₀ hc₀
      S₀).mul_eq_zero_of_forall_eq_zero'
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense₀ hθ₀ hc₀ S₀
          a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg)
          𝓕).inv
  exact quasiIso_comp (hφ := hν) (hφ' := quasiIso_comp (hφ' := this) _ _) _ _

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
