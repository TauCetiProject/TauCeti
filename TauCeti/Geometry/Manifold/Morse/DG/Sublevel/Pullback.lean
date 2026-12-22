/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.Map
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
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCollapseCocycle_ν_eq_zero_of_lt`), so the same holds
for the continuation cocycle of the direct map (`morseDirectCocycle_ν_eq_zero_of_mapsTo`) and for
its transpose, the cochain continuation cocycle (`morseDirectCochainCocycle_ν_eq_zero_of_mapsTo`).

**The pullbacks of pairs.** On the cochain side the critical points above a level span the strict
superlevel DG Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`), the cochains relative to
the sublevel, and those at or below it the sublevel DG Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`), the cochains of the sublevel.
The cochain continuation cocycle never runs from the critical points of `f₁` above `b` to the
critical points of `f₀` at or below `a`, so it restricts to both. With the identification of the
pulled-back coefficients, matched on the restrictions by
`TauCeti.TwistingCocycle.map_restrict`, this gives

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

These are the cochain pullbacks of pairs from which the relative Umkehr maps of sublevel pairs are
built, through the Poincaré–Lefschetz dualities of
`TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Lefschetz`; those Umkehr maps are not
constructed here.

The lemmas named without namespace above are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSuperlevelCochainPullbackHom`: the cochain pullback relative to the sublevels.
* `dgMorseSublevelCochainPullbackHom`: the cochain pullback of the sublevels.
* `dgMorseStrictSuperlevelCochainShortComplexPullbackHom`: the morphism of the short exact
  sequences of the two pairs.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseDirectCochainCocycle_ν_eq_zero_of_mapsTo`: the cochain continuation cocycle of a map of
  sublevel pairs never runs from above `b` to the sublevel `{f₀ ≤ a}`.
* `dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom`,
  `dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom`: the
  pullbacks of pairs commute with the inclusions and the projections.
* `δ_comp_homologyMap_dgMorseStrictSuperlevelCochainPullbackHom`: they commute with the connecting
  maps of the cohomology long exact sequences of the pairs.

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

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include hφ in
/-- **The continuation cocycle along a map of sublevels.** If `φ` maps `{f₀ ≤ a}` into
`{f₁ ≤ b}`, the entry of the continuation cocycle along `φ` from a critical point `x` of `f₀` with
`f₀ x ≤ a` to a critical point `z` of `f₁` with `b < f₁ z` vanishes: the continuation space from
`x` to `z` is empty. -/
theorem morseContinuationCocycle_ν_eq_zero_of_mapsTo (ψ : C(M, Y)) (hψ : ∀ x, θ (φ x) = ψ x)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {z : criticalPoints 𝓘(ℝ, E') f₁} (hx : f₀ x ≤ a)
    (hz : b < f₁ z) :
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ ψ hψ T).ν x z =
      0 := by
  have := isEmpty_morseContinuationSpace_of_mapsTo (hX₀ := hX₀) (hX₁ := hX₁) (hf₁ := hf₁)
    (c₀ := c₀) (c₁ := c₁) hφ hx hz
  rw [morseContinuationCocycle_ν, Subsingleton.elim (T.chain x z) 0, map_zero]

include hφ in
/-- **The continuation cocycle of the direct map along a map of sublevels.** If `φ` maps
`{f₀ ≤ a}` into `{f₁ ≤ b}`, the entry of the continuation cocycle of the direct map from a critical
point `x` of `f₀` with `f₀ x ≤ a` to a critical point `z` of `f₁` with `b < f₁ z` vanishes: the
homotopy of collapse maps does not raise `f₀`, and the continuation cocycle along `φ` vanishes from
the sublevel `{f₀ ≤ a}` to the points above `b`. -/
theorem morseDirectCocycle_ν_eq_zero_of_mapsTo {x : criticalPoints 𝓘(ℝ, E) f₀}
    {z : criticalPoints 𝓘(ℝ, E') f₁} (hx : f₀ x ≤ a) (hz : b < f₁ z) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν x
      z = 0 := by
  rw [morseDirectCocycle_ν]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases lt_or_ge (f₀ x) (f₀ y) with hxy | hyx
  · rw [barraudCorneaCollapseCocycle_ν_eq_zero_of_lt _ _ _ _ _ _ _ _ hxy, zero_mul]
  · rw [morseContinuationCocycle_ν_eq_zero_of_mapsTo hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθφ hθ T hφ _ _ (hyx.trans hx) hz, mul_zero]

include hφ in
/-- **The cochain continuation cocycle of a map of sublevels.** If `φ` maps `{f₀ ≤ a}` into
`{f₁ ≤ b}`, the entry of the cochain continuation cocycle from a critical point `z` of `f₁` with
`b < f₁ z` to a critical point `x` of `f₀` with `f₀ x ≤ a` vanishes. -/
theorem morseDirectCochainCocycle_ν_eq_zero_of_mapsTo {z : criticalPoints 𝓘(ℝ, E') f₁}
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hz : b < f₁ z) (hx : f₀ x ≤ a) :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).ν z x = 0 := by
  rw [morseDirectCochainCocycle_ν, morseDirectCocycle_ν_eq_zero_of_mapsTo hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hx hz]
  simp

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The image of the cochain cocycle of `f₀` under `C_*(Ωg)` never leaves the critical points
above `a`. -/
theorem map_barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt (a : ℝ) :
    ∀ x y, x ∈ {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x} →
      y ∉ {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x} →
        ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
          (loopChainMap R g hg)).m x y = 0 := fun x y hx hy ↦ by
  rw [TwistingCocycle.map_m, hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀
    hθ₀ hc₀ S₀ a x y hx hy, map_zero]

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The image of the cochain cocycle of `f₀` under `C_*(Ωg)` never enters the critical points at
or below `a` from outside. -/
theorem map_barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le (a : ℝ) :
    ∀ x y, x ∉ {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a} →
      y ∈ {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a} →
        ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
          (loopChainMap R g hg)).m x y = 0 := fun x y hx hy ↦ by
  rw [TwistingCocycle.map_m, hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀
    hdense₀ hθ₀ hc₀ S₀ a x y hx hy, map_zero]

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
      (map_barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg a)
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))).continuationHom
      𝓕.isDGRightModule ≫
    (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_restrict (loopChainMap R g hg)
        {x | a < f₀ x} _ _)).continuationHom 𝓕.isDGRightModule ≫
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
      (map_barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg a)
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)).continuationHom
      𝓕.isDGRightModule ≫
    (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_restrict (loopChainMap R g hg)
        {x | f₀ x ≤ a} _ _)).continuationHom 𝓕.isDGRightModule ≫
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
          (map_barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg
            a)
          (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁
            hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))).continuationHom
          𝓕.isDGRightModule ≫
        (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_restrict
            (loopChainMap R g hg) {x | a < f₀ x} _ _)).continuationHom 𝓕.isDGRightModule ≫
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
          (map_barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg
            a)
          (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁
            hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)).continuationHom
          𝓕.isDGRightModule ≫
        (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_restrict
            (loopChainMap R g hg) {x | f₀ x ≤ a} _ _)).continuationHom 𝓕.isDGRightModule ≫
        (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | f₀ x ≤ a}
          ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero'
            (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀
              a))).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv :=
  (rfl)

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
    (hS' :=
      map_barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg a)
    (hν := fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))
    (hM := 𝓕.isDGRightModule) ..).trans ?_
  have h := ofRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (loopChainMap R g hg) (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀) 𝓕
    {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x}
    (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a)
    (map_barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg a)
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
    (hT' := map_barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hX₀ hf₀ hc₀ hdense₀ hθ₀ g
      hg
      a)
    (hν := fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)
    (hM := 𝓕.isDGRightModule) ..).trans ?_
  have h := toRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (loopChainMap R g hg) (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀) 𝓕
    {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a}
    (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a)
    (map_barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg a)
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

end IsAdaptedPseudoGradient

end TauCeti
