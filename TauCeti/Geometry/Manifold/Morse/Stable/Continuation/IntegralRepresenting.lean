/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.OrientedChainSystem
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.RigidOrientation

/-!
# Integral representing continuation chain systems of the Morse continuation spaces

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `𝔬₀ : TauCeti.MorseOrientation f₀ X₀`
and `𝔬₁ : TauCeti.MorseOrientation f₁ X₁` orient their unstable manifolds. The continuation spaces
`N(x, y)` along the identity of `M` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`)
carry representing continuation chain systems with coefficients in a ring whose only unit is `1`,
such as `ZMod 2` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`).
This file gives them with integral coefficients when every continuation space has dimension at
most one, `ind x ≤ ind y + 1`, as for Morse functions on the circle.

With integral coefficients the fundamental classes are those of orientations of the unbroken
configurations, and the existence theorem
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`) asks that along
the interior of each face the product orientation be the boundary orientation, with no sign on the
faces `L₀(x, z) × N(z, y)` at the source and the sign `(-1) ^ (ind x - ind w - 1)` on the faces
`N(x, w) × L₁(w, y)` at the target. In dimension at most one these relations hold for the
following orientations:

* the rigid trajectories of `X₀` and of `X₁` and the rigid configurations are oriented by their
  signs (`IsMorseSmale.rigidTrajectoryOrientation`,
  `IsMorseSmalePair.rigidContinuationOrientation`);
* the one-dimensional continuation spaces are oriented so that the boundary orientation is the
  sign of each configuration broken at the source and minus the sign of each configuration broken
  at the target
  (`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`).

The sign of a broken configuration is the product of the signs of its two pieces
(`sourceBrokenPairSign_of_morseIndex_eq`, `targetBrokenPairSign_of_morseIndex_eq`), so the
product orientation of a face is the boundary orientation at the source, and minus it at the
target, where `ind x - ind w - 1 = -1`. These are relation (5.11) of Barraud, Damian, Humilière
and Oancea for the continuation spaces.

In dimension at most one the trajectory spaces of `X₀` and of `X₁` have index difference at most
one as well: a global minimum of `f₁` is a critical point of index `0` and a global maximum of `f₀`
one of index `dim M`. So a twisting chain system on them whose `0`-chains are the signed counts of
the rigid trajectories represents the integral fundamental classes of the orientations by the
signs. The main theorem takes the twisting chain systems in this form, in which
`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign` provides them.

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`.

## Main results

* `exists_continuationChainSystem_isRepresenting_of_morseOrientation`: when every continuation
  space has dimension at most one, a continuation chain system with integral coefficients, between
  twisting chain systems whose `0`-chains are the signed counts of the rigid trajectories,
  represents integral fundamental classes of the continuation spaces relative to their boundaries,
  and its `0`-chains are the signed counts of the rigid configurations, the coefficients of the
  integral continuation map.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  moduli spaces, relation (5.11)) and Chapter 6 (the spaces of continuation trajectories and
  their representing chain systems).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the orientations of the moduli spaces of continuation
  trajectories, and the integral continuation map).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}

variable [Countable ι] (h : hX₀.IsMorseSmalePair hX₁) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, Iio (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E) f₁, Ioi (f₁ y) ⊆ closure (range c₁))
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)

omit [Countable ι] in
/-- **A chain whose `0`-chain is the signed count of the rigid trajectories represents their
fundamental class.** For a Morse–Smale pseudo-gradient adapted to a Morse function and critical
points with `ind x = ind y + 1`, a chain of the trajectory space `L(x, y)` of cohomological degree
`0` giving every trajectory `w` its sign `ε(w)` for `𝔬` represents the cubical relative fundamental
class of an orientation identified with the orientation of the rigid trajectories by their signs,
given in a degree `d` equal to `0`. -/
private theorem isRepresentingChain_of_zeroEquiv_eq_trajectorySign
    {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
    {x y : criticalPoints 𝓘(ℝ, E) f} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (𝔬 : MorseOrientation f X)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ] (hF : finrank ℝ F = 0)
    [CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    (hj : IsOpenEmbedding (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y))
    (hjr : range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y) =
        (range (Subtype.val : ↥(range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ →
        hX.morseBrokenTrajectorySpace c x y))
    {d : ℕ} (hd : d = 0) (hFd : finrank ℝ F = d)
    (o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F d)
    (e : HEq o (h.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF))
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ}
    (ha₀ : a ∈ cubicalChainGrading _ ℤ
      ((manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f x + 1))
    (ha : ∀ w : hX.morseBrokenTrajectorySpace c x y,
      NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf hdense hxy w)) :
    IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol) := by
  subst hd
  obtain rfl := eq_of_heq e
  obtain ⟨a, rfl⟩ := exists_cubicalChainLof_eq ha₀ 0 (by push_cast; omega)
  -- Present the boundary by its own inclusion, as the rigid trajectories do.
  rw [← (h.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF).cubicalFundamentalClassRel_congr
    hFd hj hjr hcol (by simp only [Subtype.range_coe])
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le)]
  refine (isRepresentingChain_iff _ _).2 ⟨a, rfl,
    (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf hdense
      𝔬 hxy hF a).2 fun w ↦ ?_⟩
  have hw := ha w
  rwa [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hw

/-- **Twisting chain systems with the signed counts represent the classes of the rigid
orientations.** Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` whose
critical points have indices differing by at most one, and `S` a twisting chain system with
integral coefficients on its trajectory spaces whose `0`-chains give every rigid trajectory its
sign for `𝔬`. Then the unbroken trajectories carry orientations identified with the orientations of
the rigid trajectories by their signs, charted on a family of zero-dimensional spaces `F x y` and
given in the degrees `ind x - ind y - 1`, whose relative fundamental classes `S` represents: the
form in which the existence theorem asks for the twisting chain systems. -/
private theorem exists_isRepresenting_rigidTrajectoryOrientation
    {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (𝔬 : MorseOrientation f X) [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
    [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)]
    [∀ x y, ChartedSpace (F x y) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    (hF : ∀ x y, finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    [∀ x y : M, CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) :
    ∃ (hj : ∀ x y : criticalPoints 𝓘(ℝ, E) f, IsOpenEmbedding (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))
      (hcol : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsCollared (Subtype.val : ↥(range (Subtype.val :
            ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
              hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))
      (σ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
          HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
            ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat),
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f) hyx
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1),
        HEq (σ x y hyx) (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy
          (by rw [hF]; omega))) ∧
      S.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          hX.morseBrokenTrajectorySpace c x y))ᶜ)
        (fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) <
            manifoldMorseIndex 𝓘(ℝ, E) f x then
          (σ x y hyx).cubicalFundamentalClassRel (hF x y) (hj x y)
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) (hcol x y hyx) else 0) := by
  -- In index difference one, the orientation of the rigid trajectories by their signs, in the
  -- degree `ind x - ind y - 1 = 0`.
  have hσ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) :
      ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
        ∀ hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1,
          HEq o (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy
            (by rw [hF]; omega)) := by
    have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
      have := hind x y
      omega
    have e : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = 0 := by omega
    exact ⟨cast (congrArg _ e.symm) (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬
      hxy (by rw [hF]; omega)), fun _ ↦ cast_heq _ _⟩
  choose σ hσ using hσ
  -- The unbroken trajectories are open, and in index difference one there is no boundary.
  have hj (x y : criticalPoints 𝓘(ℝ, E) f) := IsOpen.isOpenEmbedding_subtypeVal
    (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
  refine ⟨hj, fun x y _ ↦ ?_, σ, hσ, (TwistingChainSystem.isRepresenting_iff _ _).2
    fun x y hyx ↦ ?_⟩
  · rw [Subtype.range_coe, compl_compl]
    exact h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf (hind x y)
  have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
    have := hind x y
    omega
  simp only [dite_eq_left hyx]
  exact isRepresentingChain_of_zeroEquiv_eq_trajectorySign h hf (hdense x y) 𝔬 hxy (F := F x y)
    (by rw [hF]; omega) (hj x y) _ _ (by omega) (hF x y) (σ x y hyx) (hσ x y hyx hxy)
    (S.mem_graded x y) (hS x y hxy)

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The face relation at the source in dimension one.** Let `ind x = ind z + 1` and
`ind z = ind y`, and let `o` orient the unbroken configurations from `x` to `y` so that its
boundary orientation at each configuration `u · v` broken at the source is the sign `ε(u) ε(v)` of
`u · v` times the class of the point. Along the face of `z`, the product of the orientations of the
rigid trajectories and of the rigid configurations by their signs is then the boundary orientation
of `o`. The orientations are given in degrees `a`, `b` and `d` equal to `0`, `0` and `1`, and
identified with the rigid orientations and `o` up to these equalities, the form in which the
existence theorem asks for them. -/
private theorem face_eq_boundary_aux {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    {F₁ F₂ F₃ F : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F₁ ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ]
    [ChartedSpace F₂ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ]
    [ChartedSpace F₃ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)]
    (hF₁ : finrank ℝ F₁ = 0) (hF₂ : finrank ℝ F₂ = 0) (hF₃ : finrank ℝ F₃ = 1)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (o : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ F₃ 1)
    (ho : ∀ (a : criticalPoints 𝓘(ℝ, E) f₀)
        (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
        (u : hX₀.morseBrokenTrajectorySpace c₀ x a)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ a y)
        (w : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (w : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x a y (u, v) →
        (o.boundary (F := F) hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
              (hdense₁ y) (by omega))
            rfl w).val =
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (a, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀
                (Ioo_subset_Iio_self.trans (hdense₀ x)) hpa u : M), (v.val.1.val.1 : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
              (ULift.up 1))
    {a b d : ℕ} (ha : a = 0) (hb : b = 0) (hd : d = 1)
    (o₁ : HomologicalOrientation ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ F₁ a)
    (o₂ : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ F₂ b)
    (o₃ : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ F₃ d)
    (e₁ : HEq o₁ (h₀.rigidTrajectoryOrientation hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x)) 𝔬₀
      hxz hF₁))
    (e₂ : HEq o₂ (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁
      hzy hF₂))
    (e₃ : HEq o₃ o) (hF₃' : finrank ℝ F₃ = d) (hab : a + b + 1 = d)
    (hA : ∀ p, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y p ∈
      (range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)
    (hφ : IsOpenEmbedding fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
      (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y).codRestrict _ hA
        (r.1.val, r.2.val))
    (r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (a + b)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))) =
      (o₃.boundary hF₃' hj (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol
          (m := a + b) hab (F := F)
          ((hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y).codRestrict _ hA
            (r.1.val, r.2.val))).val := by
  subst ha hb hd
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  -- The product of the signed point classes is the signed class of the pair, carried to the
  -- class of the broken configuration.
  rw [IsMorseSmale.coe_rigidTrajectoryOrientation_apply, coe_rigidContinuationOrientation_apply,
    ← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    localHomologyPointClass_restriction_apply, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, smul_mul_smul_comm, mul_one, map_zsmul]
  -- The boundary orientation is the sign of the configuration broken at the source.
  rw [o₃.boundary_congr hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
        (by omega)) hab _ hcol,
    ho z hxz r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    sourceBrokenPairSign_of_morseIndex_eq hxz hzy]
  -- `rfl`: the two sides differ only in the weight of the point class, `1 : ULift ℤ` against its
  -- unfolding `ULift.up 1`, and in the point, the bundled composition applied to `r` against its
  -- underlying function applied to `(r.1, r.2)`.
  rfl

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The face relation at the target in dimension one.** Let `ind x = ind w` and
`ind w = ind y + 1`, and let `o` orient the unbroken configurations from `x` to `y` so that its
boundary orientation at each configuration `v · u` broken at the target is minus the sign
`ε(v) ε(u)` of `v · u` times the class of the point. Along the face of `w`, the product of the
orientations of the rigid configurations and of the rigid trajectories by their signs is then
`(-1) ^ (ind x - ind w - 1) = -1` times the boundary orientation of `o`. The orientations are given
in degrees `a`, `b` and `d` equal to `0`, `0` and `1`, and identified with the rigid orientations
and `o` up to these equalities, the form in which the existence theorem asks for them. -/
private theorem face_eq_negOnePow_smul_boundary_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {F₁ F₂ F₃ F : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F₁ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ]
    [ChartedSpace F₂ ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ]
    [ChartedSpace F₃ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)]
    (hF₁ : finrank ℝ F₁ = 0) (hF₂ : finrank ℝ F₂ = 0) (hF₃ : finrank ℝ F₃ = 1)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (o : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ F₃ 1)
    (ho : ∀ (b : criticalPoints 𝓘(ℝ, E) f₁)
        (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x b)
        (u : hX₁.morseBrokenTrajectorySpace c₁ b y)
        (z : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (z : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x b y (v, u) →
        (o.boundary (F := F) hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
              (hdense₁ y) (by omega))
            rfl z).val =
          -(hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁
                (Ioo_subset_Ioi_self.trans (hdense₁ y)) hbr u : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
              (ULift.up 1)))
    {a b d : ℕ} (ha : a = 0) (hb : b = 0) (hd : d = 1)
    (o₁ : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ F₁ a)
    (o₂ : HomologicalOrientation ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ F₂ b)
    (o₃ : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ F₃ d)
    (e₁ : HEq o₁ (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁
      hxw hF₁))
    (e₂ : HEq o₂ (h₁.rigidTrajectoryOrientation hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y)) 𝔬₁
      hwy hF₂))
    (e₃ : HEq o₃ o) (hF₃' : finrank ℝ F₃ = d) (hab : a + b + 1 = d)
    (hA : ∀ p, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y p ∈
      (range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)
    (hφ : IsOpenEmbedding fun r :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
      (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y).codRestrict _ hA
        (r.1.val, r.2.val))
    (r : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (a + b)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1).negOnePow •
        (o₃.boundary hF₃' hj (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol
          (m := a + b) hab (F := F)
          ((hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y).codRestrict _ hA
            (r.1.val, r.2.val))).val := by
  subst ha hb hd
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  -- The product of the signed point classes is the signed class of the pair, carried to the
  -- class of the broken configuration.
  rw [coe_rigidContinuationOrientation_apply, IsMorseSmale.coe_rigidTrajectoryOrientation_apply,
    ← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    localHomologyPointClass_restriction_apply, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, smul_mul_smul_comm, mul_one, map_zsmul]
  -- The boundary orientation is minus the sign of the configuration broken at the target, and
  -- `ind x - ind w - 1 = -1`.
  rw [o₃.boundary_congr hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
        (by omega)) hab _ hcol,
    ho w hwy r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    targetBrokenPairSign_of_morseIndex_eq hxw hwy,
    show ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1) = -1 by
      omega]
  -- The sign algebra: `(-1) • -(ε • c) = ε • c`.
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, neg_neg]
  -- `rfl`: as at the source, the two sides differ only in the weight of the point class and in
  -- the presentation of the point.
  rfl

omit [Countable ι] in
include h h₀ h₁ hf₀ in
/-- **A chain representing the fundamental class of the rigid configurations is their signed
count.** For `ind x = ind y`, a chain representing the cubical relative fundamental class of an
orientation identified with the orientation of the rigid configurations by their signs, given in a
degree `d` equal to `0`, gives every configuration the sign of its end. -/
private theorem zeroEquiv_eq_pairSign_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    (hF : finrank ℝ F = 0)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hjr : range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
      (range (Subtype.val : ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    {d : ℕ} (hd : d = 0) (hFd : finrank ℝ F = d)
    (o : HomologicalOrientation
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ F d)
    (e : HEq o (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁
      hxy hF))
    {a : normalizedCubicalChainAlgebra
      (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)) ℤ}
    (ha : IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol))
    (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) v =
      hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
        (v.val.1.val.1 : M) := by
  subst hd
  obtain rfl := eq_of_heq e
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hxy.le
  have hB := (isMorseSmaleMap_id_iff.2 h).morseContinuationSpaceBoundary_eq_empty (φ := .id M)
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) h₀ h₁ hf₀ hxy.le
  -- Present the boundary by its own inclusion, as the rigid configurations do.
  rw [← (h.rigidContinuationOrientation hf₀ 𝔬₀ 𝔬₁ hxy hF).cubicalFundamentalClassRel_congr hFd hj
    hjr hcol (by simp only [Subtype.range_coe])
    (@isCollared_of_isEmpty _ _ _ _ (Set.isEmpty_coe_sort.2 hB)
      (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y) →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))),
    isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff hf₀
    𝔬₀ 𝔬₁ hxy hF h₀ h₁ a).1 ha v

omit [Countable ι] in
include h hf₀ in
/-- In dimensions zero and one, an orientation of the unbroken configurations in the degree
`ind x - ind y`, charted on a family of spaces `G x y` of that dimension: the orientation of the
rigid configurations by their signs in dimension zero, and a given orientation `O` in dimension
one, up to the equality of degrees. -/
private theorem exists_heq_rigidContinuationOrientation
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {G : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ → Type}
    [∀ x y, NormedAddCommGroup (G x y)] [∀ x y, NormedSpace ℝ (G x y)]
    [∀ x y, FiniteDimensional ℝ (G x y)]
    [∀ x y, ChartedSpace (G x y)
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    (hG : ∀ x y, finrank ℝ (G x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
    (O : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 →
      HomologicalOrientation
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ (G x y) 1) :
    ∃ τ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
        (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        HomologicalOrientation
          ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ (G x y)
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
      (∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) hyx
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y),
        HEq (τ x y hyx) (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
          (F := G x y) hf₀ 𝔬₀ 𝔬₁ hxy (by rw [hG]; omega))) ∧
      ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) hyx
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1),
        HEq (τ x y hyx) (O x y hxy) := by
  have hτ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
      ∃ o : HomologicalOrientation
          ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ (G x y)
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
        (∀ hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y,
          HEq o (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (F := G x y)
            hf₀ 𝔬₀ 𝔬₁ hxy (by rw [hG]; omega))) ∧
        ∀ hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1,
          HEq o (O x y hxy) := by
    rcases (by have := hind x y; omega :
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y ∨
          manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) with h0 | h1
    · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 0 := by omega
      exact ⟨cast (congrArg _ e.symm) (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀)
        (c₁ := c₁) (F := G x y) hf₀ 𝔬₀ 𝔬₁ h0 (by rw [hG]; omega)), fun _ ↦ cast_heq _ _,
        fun h1 ↦ by omega⟩
    · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 1 := by omega
      exact ⟨cast (congrArg _ e.symm) (O x y h1), fun h0 ↦ by omega, fun _ ↦ cast_heq _ _⟩
  choose τ hτ₀ hτ₁ using hτ
  exact ⟨τ, hτ₀, hτ₁⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- Integral representing continuation chain systems in dimension at most one, for any family of
subsets `A` equal to the boundaries of the continuation spaces written as the complements of the
ranges of the inclusions of their unbroken parts, the form in which
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation` produces them. The
trajectory spaces of `X₀` and of `X₁` are asked to have index difference at most one. -/
private theorem exists_isRepresenting_of_morseOrientation_compl_range
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (hind₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ y + 1)
    (hind₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
    (hS₀ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₀)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ y + 1)
      (w : hX₀.morseBrokenTrajectorySpace c₀ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₀.chain x y 0) w =
        hX₀.trajectorySign (𝔬₀.chart x) (𝔬₀.chart y) (𝔬₀.orientation x) (𝔬₀.orientation y) hxy
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x))
            hxy w))
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₁)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₁ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (w : hX₁.morseBrokenTrajectorySpace c₁ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain x y 0) w =
        hX₁.trajectorySign (𝔬₁.chart x) (𝔬₁.chart y) (𝔬₁.orientation x) (𝔬₁.orientation y) hxy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y))
            hxy w))
    {A : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      Set (TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))}
    (hA : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ =
        A x y) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
        ((TopPair.ofSubset (A x y)).cubicalChainComplex ℤ).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
      (∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
          IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting A ν ∧
        ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
          (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain x y 0) v =
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
              (v.val.1.val.1 : M) := by
  -- The proof applies `ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`: it
  -- sets up the manifold structures and collars, chooses the orientations, and discharges the face
  -- conditions by `face_eq_boundary_aux` and `face_eq_negOnePow_smul_boundary_aux`; the signed
  -- counts then come from `zeroEquiv_eq_pairSign_aux`.
  obtain rfl := funext₂ hA
  have hIoo₀ (x y : criticalPoints 𝓘(ℝ, E) f₀) : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀) :=
    Ioo_subset_Iio_self.trans (hdense₀ x)
  have hIoo₁ (x y : criticalPoints 𝓘(ℝ, E) f₁) : Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁) :=
    Ioo_subset_Ioi_self.trans (hdense₁ y)
  have hjB (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : (range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ =
      hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y := by
    rw [Subtype.range_coe, compl_compl]
  have (x y : M) := h₀.compactSpace_morseContinuationSpace (ContinuousMap.id M) h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x y
  have := h₀.compactSpace_morseBrokenTrajectorySpace hf₀ hc₀ (c := c₀)
  have := h₁.compactSpace_morseBrokenTrajectorySpace hf₁ hc₁ (c := c₁)
  have hj (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
      IsOpenEmbedding (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) :=
    IsOpen.isOpenEmbedding_subtypeVal
      (h₀.isClosed_morseContinuationSpaceBoundary (φ := ContinuousMap.id M) hc₀ hc₁ h₁ hf₀ x y
        (hIoo₀ x) fun w ↦ hIoo₁ w y).isOpen_compl
  have hcol (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :=
    (hjB x y).symm ▸ h.isCollared_morseContinuationSpaceBoundary_of_le_add_two (hf₁ := hf₁) h₀ h₁
      hf₀ hc₀ hc₁ hdense₀ hdense₁ ((hind x y).trans (Nat.le_succ _))
      fun _ ↦ absurd (hind x y) (by omega)
  -- The unbroken trajectories and configurations are manifolds of dimensions `ind x - ind y - 1`
  -- and `ind x - ind y`, and the boundaries of the continuation spaces of dimension
  -- `ind x - ind y - 1`.
  let F₀ (x y : criticalPoints 𝓘(ℝ, E) f₀) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat)
  let F₁ (x y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat)
  let G (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
  let E' (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat)
  let (x y : criticalPoints 𝓘(ℝ, E) f₀) : ChartedSpace (F₀ x y)
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ :=
    (h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hIoo₀
      fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f₁) : ChartedSpace (F₁ x y)
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ :=
    (h₁.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hIoo₁
      fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : ChartedSpace (G x y)
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ :=
    ((isMorseSmaleMap_id_iff.2 h).nonempty_chartedSpace_compl_morseContinuationSpaceBoundary
      (φ := ContinuousMap.id M) (p := x) (r := y) hf₀ contMDiff_id hf₁ c₀ c₁
      fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : ChartedSpace (E' x y)
      ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :=
    (hjB x y).symm ▸ (h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁
      hIoo₀ hIoo₁ (hdense₀ x) (hdense₁ y) ((hind x y).trans (by omega)) fun _ ↦ by omega).some
  -- The rigid trajectories are oriented by their signs, and the twisting chain systems represent
  -- their fundamental classes.
  obtain ⟨hj₀, hcolO₀, σ₀, hσ₀, hS₀'⟩ := exists_isRepresenting_rigidTrajectoryOrientation h₀ hf₀
    hc₀ hIoo₀ 𝔬₀ hind₀ (F := F₀) (fun _ _ ↦ finrank_euclideanSpace_fin) hS₀
  obtain ⟨hj₁, hcolO₁, σ₁, hσ₁, hS₁'⟩ := exists_isRepresenting_rigidTrajectoryOrientation h₁ hf₁
    hc₁ hIoo₁ 𝔬₁ hind₁ (F := F₁) (fun _ _ ↦ finrank_euclideanSpace_fin) hS₁
  -- The continuation spaces: the rigid configurations by their signs in dimension zero, and in
  -- dimension one an orientation whose boundary orientation is given by the signs of the broken
  -- configurations.
  choose O hO using fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) ↦
      h.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul hf₀ 𝔬₀ 𝔬₁ h₀ h₁
        hc₀ hc₁ (hdense₀ x) (hdense₁ y) hxy (E₁ := G x y) (F := E' x y)
        (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨τ, hτ₀, hτ₁⟩ := exists_heq_rigidContinuationOrientation h hf₀ 𝔬₀ 𝔬₁ hind (G := G)
    (fun _ _ ↦ finrank_euclideanSpace_fin) O
  obtain ⟨T, hT⟩ := ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ hX₀.morseBrokenTrajectorySpace c₀ x y)
    (M' := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ hX₁.morseBrokenTrajectorySpace c₁ x y)
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) (ι' := hX₁.morseBrokenTrajectorySpaceComp hc₁)
    (κ := fun x y z ↦ hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (κ' := fun x y z ↦ hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z)
    (o := fun _ _ ↦ Subtype.val) (o' := fun _ _ ↦ Subtype.val) (j := fun _ _ ↦ Subtype.val)
    (F := F₀) (F' := F₁) (G := G) (E := E') (σ := σ₀) (σ' := σ₁) (τ := τ)
    (ν := fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x then
      (τ x y hyx).cubicalFundamentalClassRel finrank_euclideanSpace_fin (hj x y)
        (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) (hcol x y hyx) else 0)
    hj₀ (fun _ _ _ ↦ finrank_euclideanSpace_fin) hcolO₀ (fun x y hyx ↦ by exact dite_eq_left hyx)
    hS₀' hj₁ (fun _ _ _ ↦ finrank_euclideanSpace_fin) hcolO₁
    (fun x y hyx ↦ by exact dite_eq_left hyx) hS₁'
    hj (fun _ _ _ ↦ finrank_euclideanSpace_fin) (fun _ _ _ ↦ finrank_euclideanSpace_fin) hcol
    (fun x y hyx ↦ dite_eq_left hyx)
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceSourceComp_assoc _ hX₁ hf₁ hc₀ x w z y a b d)
    (fun x w z y a b d ↦
      hX₀.morseContinuationSpaceTargetComp_sourceComp _ hX₁ hf₁ hc₀ hc₁ x w z y a b d)
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceTargetComp_assoc _ hX₁ hf₁ hc₁ x w z y a b d)
    (fun x z y _ _ p ↦ (hjB x y).symm ▸
      morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hIoo₀ x z) p)
    (fun x w y _ _ p ↦ (hjB x y).symm ▸
      morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hIoo₁ w y) p)
    (fun x z y _ _ ↦ isOpenEmbedding_codRestrict_morseContinuationSpaceSourceComp h₀ h₁ hf₀ hc₀
      hc₁ hdense₀ hdense₁ x z y _)
    (fun x w y _ _ ↦ isOpenEmbedding_codRestrict_morseContinuationSpaceTargetComp h₀ h₁ hf₀ hc₀
      hc₁ hdense₀ hdense₁ x w y _)
    (fun x y _ ↦ dense_setOf_mem_range_morseContinuationSpaceComp h h₀ h₁ hf₀ hc₀ hc₁ hdense₀
      hdense₁ x y)
    (fun x z z' y _ _ hz ↦ by
      rw [Set.range_restrict_prod]
      exact disjoint_range_morseContinuationSpaceSourceComp_image hc₀ hIoo₀ hz)
    (fun x z w y _ _ ↦ by
      rw [Set.range_restrict_prod]
      exact (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp hc₀ hc₁
        (hIoo₁ w y)).mono_right (image_mono (prod_mono (subset_univ _) subset_rfl)))
    (fun x w z y _ _ ↦ by
      rw [Set.range_restrict_prod]
      exact (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp hc₀ hc₁
        (hIoo₀ x z)).mono_right (image_mono (prod_mono subset_rfl (subset_univ _))))
    (fun x w w' y _ _ hw ↦ by
      rw [Set.range_restrict_prod]
      exact disjoint_range_morseContinuationSpaceTargetComp_image hc₁ hIoo₁ hw)
    (fun x z y _ _ ↦ mapsTo_codRestrict_morseContinuationSpaceSourceComp hc₀ x z y _)
    (fun x w y _ _ ↦ mapsTo_codRestrict_morseContinuationSpaceTargetComp hc₁ x w y _)
    (fun x z y hyz hzx r ↦ by
      have := hind x y
      exact face_eq_boundary_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ (by omega) (by omega)
        (F := E' x y) (by rw [finrank_euclideanSpace_fin]; omega)
        (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; omega)
        (hj x y) (hcol x y (by omega)) (O x y (by omega)) (hO x y (by omega)).1 (by omega)
        (by omega) (by omega) (σ₀ x z hzx) (τ z y hyz) (τ x y (by omega))
        (hσ₀ x z hzx (by omega)) (hτ₀ z y hyz (by omega)) (hτ₁ x y _ (by omega))
        finrank_euclideanSpace_fin (by omega) _ _ r)
    (fun x w y hyw hwx r ↦ by
      have := hind x y
      exact face_eq_negOnePow_smul_boundary_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ (by omega)
        (by omega) (F := E' x y) (by rw [finrank_euclideanSpace_fin]; omega)
        (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; omega)
        (hj x y) (hcol x y (by omega)) (O x y (by omega)) (hO x y (by omega)).2 (by omega)
        (by omega) (by omega) (τ x w hwx) (σ₁ w y hyw) (τ x y (by omega))
        (hτ₀ x w hwx (by omega)) (hσ₁ w y hyw (by omega)) (hτ₁ x y _ (by omega))
        finrank_euclideanSpace_fin (by omega) _ _ r)
  refine ⟨_, fun x y hyx ↦ ?_, T, hT, fun x y hxy v ↦ ?_⟩
  · rw [dite_eq_left (Nat.cast_le.2 hyx)]
    exact HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _
  · have hT' := (ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y (by omega)
    rw [dite_eq_left (by omega)] at hT'
    exact zeroEquiv_eq_pairSign_aux h h₀ h₁ hf₀ 𝔬₀ 𝔬₁ hxy
      (by rw [finrank_euclideanSpace_fin]; omega) (hj x y) _ (hcol x y (by omega))
      (by omega) finrank_euclideanSpace_fin (τ x y (by omega)) (hτ₀ x y _ hxy) hT' v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [Countable ι] in
include hf₁ in
/-- If every continuation space along the identity has dimension at most one, so does every
trajectory space of `X₀`: a global minimum of `f₁` is a critical point of index `0`, so every
critical point of `f₀` has index at most one. -/
private theorem manifoldMorseIndex_le_add_one_of_le_add_one_left
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (x y : criticalPoints 𝓘(ℝ, E) f₀) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ y + 1 := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    hf₁.contMDiff.continuous.continuousOn
  have hmin : IsLocalMin f₁ m := .of_forall fun z ↦ hm (mem_univ z)
  have := hind x ⟨m, hmin.mem_criticalPoints BoundarylessManifold.isInteriorPoint⟩
  rw [manifoldMorseIndex_eq_zero_of_isLocalMin (hf₁.contMDiff.contMDiffAt.of_le (by norm_cast))
    BoundarylessManifold.isInteriorPoint hmin] at this
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [Countable ι] in
include hf₀ in
/-- If every continuation space along the identity has dimension at most one, so does every
trajectory space of `X₁`: a global maximum of `f₀` is a critical point of index `dim M`, so every
critical point of `f₁` has index at least `dim M - 1`. -/
private theorem manifoldMorseIndex_le_add_one_of_le_add_one_right
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (x y : criticalPoints 𝓘(ℝ, E) f₁) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    hf₀.contMDiff.continuous.continuousOn
  have hmax : IsLocalMax f₀ m := .of_forall fun z ↦ hm (mem_univ z)
  have hcrit : m ∈ criticalPoints 𝓘(ℝ, E) f₀ :=
    hmax.mem_criticalPoints BoundarylessManifold.isInteriorPoint
  have := hind ⟨m, hcrit⟩ y
  rw [(hf₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)).manifoldMorseIndex_eq_finrank_of_isLocalMax
      (hf₀.contMDiff.contMDiffAt.of_le (by norm_cast)) BoundarylessManifold.isInteriorPoint
      hmax] at this
  have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f₁) (x := (x : M))
  omega

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Integral representing continuation chain systems in dimension at most one.** Let `X₀` and
`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
boundaryless manifold, forming a Morse–Smale pair, let `𝔬₀` and `𝔬₁` orient their unstable
manifolds, and record broken half-trajectories on countably many levels `c₀` and `c₁` that avoid
the critical values, with `c₀` dense below every critical value of `f₀` and `c₁` dense above every
critical value of `f₁`. Suppose that every continuation space `N(x, y)` along the identity has
dimension at most one, `ind x ≤ ind y + 1`, as for Morse functions on the circle, and let `S₀` and
`S₁` be twisting chain systems with integral coefficients on the trajectory spaces of `X₀` and of
`X₁` whose `0`-chains give every rigid trajectory its sign for `𝔬₀`, respectively `𝔬₁`.

Then every continuation space `N(x, y)` with `ind y ≤ ind x` has an integral fundamental class
`ν x y` of `H_{ind x - ind y}(N(x, y), ∂N(x, y); ℤ)` relative to its boundary, and some
continuation chain system from `S₀` to `S₁` represents these classes and gives every rigid
continuation trajectory the sign of its end for `𝔬₀` and `𝔬₁`: its `0`-chains are the coefficients
of the integral continuation map. This is the integral form of
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`, with the
orientations of the continuation spaces of Barraud, Damian, Humilière and Oancea, Chapter 6. -/
theorem exists_continuationChainSystem_isRepresenting_of_morseOrientation
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
    (hS₀ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₀)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ y + 1)
      (w : hX₀.morseBrokenTrajectorySpace c₀ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₀.chain x y 0) w =
        hX₀.trajectorySign (𝔬₀.chart x) (𝔬₀.chart y) (𝔬₀.orientation x) (𝔬₀.orientation y) hxy
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x))
            hxy w))
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₁)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₁ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (w : hX₁.morseBrokenTrajectorySpace c₁ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain x y 0) w =
        hX₁.trajectorySign (𝔬₁.chart x) (𝔬₁.chart y) (𝔬₁.orientation x) (𝔬₁.orientation y) hxy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y))
            hxy w)) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
        ((TopPair.ofSubset
          (X := TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x
            y)).cubicalChainComplex ℤ).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
      (∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
          IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)
          ν ∧
        ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
          (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain x y 0) v =
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
              (v.val.1.val.1 : M) :=
  exists_isRepresenting_of_morseOrientation_compl_range h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁
    hind (manifoldMorseIndex_le_add_one_of_le_add_one_left (hf₁ := hf₁) hind)
    (manifoldMorseIndex_le_add_one_of_le_add_one_right hf₀ hind) hS₀ hS₁
    fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]


end TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair
