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
# Integral representing continuation chain systems in dimension at most one

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `𝔬₀` and `𝔬₁` orient their unstable
manifolds. With coefficients in a ring whose only unit is `1`, such as `ZMod 2`, the continuation
spaces `N(x, y)` along the identity carry unique fundamental classes, and representing continuation
chain systems exist (`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_isCollared`
and `IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing`). With integral coefficients the
fundamental classes are those of orientations, and the face chains must carry the signs of
relation (5.11) of Barraud, Damian, Humilière and Oancea. This file proves the integral statement
when every continuation space has dimension at most one, `ind x ≤ ind y + 1`, as for Morse
functions on the circle: the integral counterpart of the mod-two `_of_le_add_one`
(`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`).

Let `S₀` and `S₁` be twisting chain systems with integral coefficients on the trajectory spaces of
`X₀` and `X₁` representing classes relative to the boundaries, whose `0`-chains give every rigid
trajectory its sign, as those of `IsMorseSmale.exists_isRepresenting_of_morseOrientation` do. Then
the continuation spaces with `ind y ≤ ind x` carry integral fundamental classes relative to their
boundaries, represented by a continuation chain system from `S₀` to `S₁` whose `0`-chains give every
rigid continuation trajectory the sign of its end: the coefficients of the integral continuation
map (`TauCeti.IsAdaptedPseudoGradient.signedPairMap`).

## Proof

The classes are those of orientations `τ` of the unbroken configurations: in dimension zero the
orientation of the rigid configurations by their signs
(`IsMorseSmalePair.rigidContinuationOrientation`), and in dimension one the orientation whose
boundary orientation is given by the signs of the broken configurations
(`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`). The
existence theorem from faces (`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_faces`)
asks, at each interior point of a face of a one-dimensional continuation space, for a comparison of
the cross product of the classes of the two factors with the boundary of the class of `τ`.

* A face at the source is the composite `u · v` of a rigid trajectory `u` of `X₀` and a rigid
  configuration `v`. Since the `0`-chains of `S₀` are the signed counts, the class it represents on
  a rigid trajectory space is that of the orientation by the signs, by
  `IsMorseSmale.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff`,
  and the product orientation `ε(u) ε(v)` is the boundary orientation, with no sign.
* A face at the target is the composite `v · w` of a rigid configuration `v` and a rigid trajectory
  `w` of `X₁`, where the boundary orientation is `-ε(v) ε(w)`, so that the product orientation is
  `(-1) ^ (ind x - ind w - 1) = -1` times it, the sign the existence theorem asks for.

Only rigid trajectory spaces occur in the faces of continuation spaces of dimension at most one, so
nothing is asked of `S₀` and `S₁` in higher index differences.

## Main results

* `IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`: in dimension
  at most one, integral fundamental classes of the continuation spaces relative to their
  boundaries exist and are represented by a continuation chain system with integral coefficients
  between two twisting chain systems with the signed counts, whose `0`-chains are the signed
  counts of the rigid continuation trajectories.

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  moduli spaces, relation (5.11)) and Chapter 6 (the continuation cocycles and their representing
  chain systems).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the integral continuation map).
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
include h₀ h₁ in
/-- **A chain representing the fundamental class of the rigid continuation trajectories is their
signed count.** For `ind x = ind y`, a chain representing the cubical relative fundamental class of
an orientation identified with the orientation of the rigid continuation trajectories by their
signs, given in a degree `d` equal to `0`, gives every configuration the sign of its end. -/
private theorem zeroEquiv_eq_pairSign_of_heq_rigidContinuationOrientation
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    (hF : finrank ℝ F = 0) [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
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
    (o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      F d)
    (e : HEq o (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁ hxy hF))
    {a : normalizedCubicalChainAlgebra
      (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)) ℤ}
    (ha : IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol))
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) uv =
      hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
        (uv.val.1.val.1 : M) := by
  subst hd
  obtain rfl := eq_of_heq e
  have hB := (isMorseSmaleMap_id_iff.2 h).morseContinuationSpaceBoundary_eq_empty (φ := .id M)
    h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hxy.le
  -- Present the boundary by its own inclusion, as the rigid continuation trajectories do.
  rw [← HomologicalOrientation.cubicalFundamentalClassRel_congr _ hFd hj hjr hcol
    (by simp only [Subtype.range_coe])
    (@isCollared_of_isEmpty _ _ _ _ (Set.isEmpty_coe_sort.2 hB) (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y) →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)),
    isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff hf₀
    𝔬₀ 𝔬₁ hxy hF h₀ h₁ a).1 ha uv


include h₁ hc₁ hdense₁ in
open MonoidalCategory HomologicalComplex Limits in
/-- **The face condition at a configuration broken at the source.** For `ind x = ind z + 1` and
`ind z = ind y`, let `μ` be a class of `H₀(L₀(x, z), ∂L₀(x, z))` represented by a chain giving
every rigid trajectory of `X₀` its sign, `τ₂` an orientation identified with the orientation of the
rigid continuation trajectories from `z` to `y` by their signs, and `τ₃` one identified with an
orientation `O` of the one-dimensional unbroken configurations from `x` to `y` whose boundary
orientation is given by the signs of the configurations broken at the source. At a point `a` of the
interior of the face of `z`, the cross product of `μ` and the class of `τ₂`, carried to the local
homology of the boundary at `a`, is the image of the boundary of the class of `τ₃`: the hypothesis
`hface` of `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_faces`. The degrees are given
as `p`, `q`, `n` and `m`, equal to `0`, `0`, `1` and `0`, the form in which they occur there. -/
private theorem face_source {x z : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    {p q n m : ℕ} (hp : p = 0) (hq : q = 0) (hn : n = 1) (hm₀ : m = 0)
    {μ : ((TopPair.ofSubset ((range (Subtype.val :
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
        TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ)).cubicalChainComplex ℤ).homology
      p}
    {s : normalizedCubicalChainAlgebra (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)) ℤ}
    (hs : IsRepresentingChain s μ)
    (hsign : ∀ u : hX₀.morseBrokenTrajectorySpace c₀ x z,
      NormalizedCubicalChain.zeroEquiv _ ℤ (s 0) u =
        hX₀.trajectorySign (𝔬₀.chart x) (𝔬₀.chart z) (𝔬₀.orientation x) (𝔬₀.orientation z) hxz
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x))
            hxz u))
    {G₂ G₃ F : Type} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace G₂ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ]
    [ChartedSpace G₃ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)]
    (hG₂ : finrank ℝ G₂ = q) (hG₃ : finrank ℝ G₃ = n)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)]
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj₂ : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y))
    (hj₃ : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hcol₂ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y))
    (hcol₃ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (τ₂ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ
      G₂ q)
    (e₂ : HEq τ₂ (h.rigidContinuationOrientation (F := G₂) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀
      𝔬₀ 𝔬₁ hzy (hG₂.trans hq)))
    (O : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      G₃ 1)
    (hO : ∀ (b : criticalPoints 𝓘(ℝ, E) f₀)
        (hxb : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ b + 1)
        (u : hX₀.morseBrokenTrajectorySpace c₀ x b)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ b y)
        (w : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (w : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x b y (u, v) →
        (O.boundary (F := F) (hG₃.trans hn) hj₃
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
              (by omega)) rfl w).val =
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (b, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀
                (Ioo_subset_Iio_self.trans (hdense₀ x)) hxb u : M), (v.val.1.val.1 : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
              (ULift.up 1))
    (τ₃ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      G₃ n)
    (e₃ : HEq τ₃ O)
    (hB : ∀ p, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
    {a : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ}
    (ha : (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) ∈
      range fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y (r.1.val, r.2.val))
    (hm : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))ᶜ :
              Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))).fst))
        ((hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y).codRestrict _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))ᶜ :
              Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))))
      ({a}ᶜ : Set ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ hm))
        m).hom
      ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ
          (TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
              TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
                Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z))))
          (TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))ᶜ :
                Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z y)))))
          m).hom
        ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ (by omega) ≫
          cubicalHomologyKunnethPair ℤ _ _ _).hom
          (μ ⊗ₜ τ₂.cubicalFundamentalClassRel hG₂ hj₂
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₂))) =
      (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)).map))
          m).hom
        (((TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :
                Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x
                  y)))).cubicalHomologyδ ℤ n m (by omega)).hom
          (τ₃.cubicalFundamentalClassRel hG₃ hj₃
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₃)) := by
  subst hp hq hn hm₀
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  -- The rigid trajectories of `X₀` from `x` to `z`, oriented by their signs.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ :=
    (h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀
      (fun x _ ↦ Ioo_subset_Iio_self.trans (hdense₀ x)) fun _ ↦ by omega).some
  have hF₁ : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have := h₀.compactSpace_morseBrokenTrajectorySpace hf₀ hc₀ (c := c₀) x z
  have ho₁ := h₀.isOpenEmbedding_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary_of_le_add_one
    (c := c₀) hf₀ hxz.le
  have hcol₁ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
        hX₀.morseBrokenTrajectorySpace c₀ x z))ᶜ → hX₀.morseBrokenTrajectorySpace c₀ x z) := by
    rw [Subtype.range_coe, compl_compl]
    exact h₀.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf₀ hxz.le
  -- The class `μ`, represented by the signed count, is that of the orientation by the signs.
  obtain ⟨c, hc, hrep⟩ := (isRepresentingChain_iff _ _).1 hs
  have hμ := hrep.unique
    ((h₀.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf₀
      (Ioo_subset_Iio_self.trans (hdense₀ x)) 𝔬₀ hxz hF₁ c).2 fun u ↦ by
        rw [← hsign u, ← hc, cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same])
  rw [← HomologicalOrientation.cubicalFundamentalClassRel_congr _ hF₁ ho₁
    (by simp only [Subtype.range_coe])
    (h₀.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf₀ hxz.le)
    (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₁] at hμ
  subst hμ
  refine HomologicalOrientation.face_eq_boundary _ _ hF₁ hG₂ ho₁ hj₂ hcol₁ hcol₂
    (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) _ hG₃ hj₃ hcol₃ (by omega) (E := F)
    (by omega) (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y) hB
    (isOpenEmbedding_codRestrict_morseContinuationSpaceSourceComp h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      x z y hB) (fun r ↦ ?_) ha hm
  -- The product of the signed point classes is the signed class of the pair, carried to the
  -- class of the broken configuration, and the boundary orientation there is given by its sign.
  rw [h₀.coe_rigidTrajectoryOrientation_apply, h.coe_rigidContinuationOrientation_apply,
    ← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    localHomologyPointClass_restriction_apply, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, smul_mul_smul_comm, mul_one, map_zsmul,
    HomologicalOrientation.boundary_congr _ hG₃ hj₃ (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
        (by omega)) (by omega) _ hcol₃,
    hO z hxz r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    sourceBrokenPairSign_of_morseIndex_eq hxz hzy]
  rfl

include h₀ hc₀ hdense₀ in
open MonoidalCategory HomologicalComplex Limits in
/-- **The face condition at a configuration broken at the target.** For `ind x = ind w` and
`ind w = ind y + 1`, let `τ₁` be an orientation identified with the orientation of the rigid
continuation trajectories from `x` to `w` by their signs, `μ` a class of `H₀(L₁(w, y), ∂L₁(w, y))`
represented by a chain giving every rigid trajectory of `X₁` its sign, and `τ₃` an orientation
identified with an orientation `O` of the one-dimensional unbroken configurations from `x` to `y`
whose boundary orientation is given by minus the signs of the configurations broken at the target.
At a point `a` of the interior of the face of `w`, the cross product of the class of `τ₁` and `μ`,
carried to the local homology of the boundary at `a`, is `(-1) ^ (ind x - ind w - 1) = -1` times
the image of the boundary of the class of `τ₃`: the hypothesis `hface'` of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_faces`. The degrees are given as `p`,
`q`, `n` and `m`, equal to `0`, `0`, `1` and `0`, the form in which they occur there. -/
private theorem face_target {x : criticalPoints 𝓘(ℝ, E) f₀} {w y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {p q n m : ℕ} (hp : p = 0) (hq : q = 0) (hn : n = 1) (hm₀ : m = 0)
    {μ : ((TopPair.ofSubset ((range (Subtype.val :
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ)).cubicalChainComplex ℤ).homology
      q}
    {s : normalizedCubicalChainAlgebra (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)) ℤ}
    (hs : IsRepresentingChain s μ)
    (hsign : ∀ u : hX₁.morseBrokenTrajectorySpace c₁ w y,
      NormalizedCubicalChain.zeroEquiv _ ℤ (s 0) u =
        hX₁.trajectorySign (𝔬₁.chart w) (𝔬₁.chart y) (𝔬₁.orientation w) (𝔬₁.orientation y) hwy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y))
            hwy u))
    {G₁ G₃ F : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace G₁ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ]
    [ChartedSpace G₃ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)]
    (hG₁ : finrank ℝ G₁ = p) (hG₃ : finrank ℝ G₃ = n)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)]
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj₁ : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w))
    (hj₃ : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hcol₁ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w))
    (hcol₃ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (τ₁ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ
      G₁ p)
    (e₁ : HEq τ₁ (h.rigidContinuationOrientation (F := G₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀
      𝔬₀ 𝔬₁ hxw (hG₁.trans hp)))
    (O : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      G₃ 1)
    (hO : ∀ (b : criticalPoints 𝓘(ℝ, E) f₁)
        (hby : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x b)
        (u : hX₁.morseBrokenTrajectorySpace c₁ b y)
        (a : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x b y (v, u) →
        (O.boundary (F := F) (hG₃.trans hn) hj₃
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
              (by omega)) rfl a).val =
          -(hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁
                (Ioo_subset_Ioi_self.trans (hdense₁ y)) hby u : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set _) a).hom
              (ULift.up 1)))
    (τ₃ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      G₃ n)
    (e₃ : HEq τ₃ O)
    (hB : ∀ p, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
    {a : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ}
    (ha : (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) ∈
      range fun r : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y (r.1.val, r.2.val))
    (hm : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)))ᶜ :
              Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))).fst))
        ((hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y).codRestrict _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)))ᶜ :
              Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))))
      ({a}ᶜ : Set ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ hm))
        m).hom
      ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ
          (TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)))ᶜ :
                Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w))))
          (TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
              TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ :
                Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))))
          m).hom
        ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ (by omega) ≫
          cubicalHomologyKunnethPair ℤ _ _ _).hom
          (τ₁.cubicalFundamentalClassRel hG₁ hj₁
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₁ ⊗ₜ μ))) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1).negOnePow •
      (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)).map))
          m).hom
        (((TopPair.ofSubset ((range (Subtype.val :
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :
                Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x
                  y)))).cubicalHomologyδ ℤ n m (by omega)).hom
          (τ₃.cubicalFundamentalClassRel hG₃ hj₃
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₃)) := by
  subst hp hq hn hm₀
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₃
  -- The rigid trajectories of `X₁` from `w` to `y`, oriented by their signs.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ :=
    (h₁.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₁ hc₁
      (fun _ y ↦ Ioo_subset_Ioi_self.trans (hdense₁ y)) fun _ ↦ by omega).some
  have hF₂ : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have := h₁.compactSpace_morseBrokenTrajectorySpace hf₁ hc₁ (c := c₁) w y
  have ho₂ := h₁.isOpenEmbedding_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary_of_le_add_one
    (c := c₁) hf₁ hwy.le
  have hcol₂ : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
        hX₁.morseBrokenTrajectorySpace c₁ w y))ᶜ → hX₁.morseBrokenTrajectorySpace c₁ w y) := by
    rw [Subtype.range_coe, compl_compl]
    exact h₁.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf₁ hwy.le
  -- The class `μ`, represented by the signed count, is that of the orientation by the signs.
  obtain ⟨c, hc, hrep⟩ := (isRepresentingChain_iff _ _).1 hs
  have hμ := hrep.unique
    ((h₁.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf₁
      (Ioo_subset_Ioi_self.trans (hdense₁ y)) 𝔬₁ hwy hF₂ c).2 fun u ↦ by
        rw [← hsign u, ← hc, cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same])
  rw [← HomologicalOrientation.cubicalFundamentalClassRel_congr _ hF₂ ho₂
    (by simp only [Subtype.range_coe])
    (h₁.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf₁ hwy.le)
    (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) hcol₂] at hμ
  subst hμ
  refine HomologicalOrientation.face_eq_negOnePow_smul_boundary _ _ hG₁ hF₂ hj₁ ho₂ hcol₁ hcol₂
    (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) _ hG₃ hj₃ hcol₃ (by omega) (E := F)
    (by omega) (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y) hB
    (isOpenEmbedding_codRestrict_morseContinuationSpaceTargetComp h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      x w y hB) _ (fun r ↦ ?_) ha hm
  -- The product of the signed point classes is the signed class of the pair, carried to the
  -- class of the broken configuration; the boundary orientation there is minus its sign, and
  -- `ind x - ind w - 1 = -1`.
  rw [h.coe_rigidContinuationOrientation_apply, h₁.coe_rigidTrajectoryOrientation_apply,
    ← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    localHomologyPointClass_restriction_apply, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, smul_mul_smul_comm, mul_one, map_zsmul,
    HomologicalOrientation.boundary_congr _ hG₃ hj₃ (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y)
        (by omega)) (by omega) _ hcol₃,
    hO w hwy r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    targetBrokenPairSign_of_morseIndex_eq hxw hwy,
    show ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1) = -1 by
      omega]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, neg_neg]
  rfl

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
open MonoidalCategory HomologicalComplex Limits in
/-- **Representing continuation chain systems from the face conditions.** When every continuation
space along the identity has dimension at most one, the hypotheses of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_faces` other than its two face conditions
hold for the continuation spaces, their boundaries written as the complements of the unbroken
configurations, so some continuation chain system with integral coefficients represents classes
`ν` satisfying the face conditions. -/
private theorem exists_isRepresenting_of_faces_compl_range
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      ((TopPair.ofSubset (X := TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
        (range (Subtype.val : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ →
          TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y)))ᶜ).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
    (hS₀ : S₀.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀)
      (fun x y ↦ ((range (Subtype.val : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ →
        TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y)))ᶜ :
          Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y)))) μ₀)
    {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      ((TopPair.ofSubset (X := TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
        (range (Subtype.val : ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ →
          TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y)))ᶜ).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat}
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : S₁.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁)
      (fun x y ↦ ((range (Subtype.val : ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ →
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y)))ᶜ :
          Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y)))) μ₁)
    {ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
        (range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x
              y)))ᶜ).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat}
    {E' : ∀ (_ : criticalPoints 𝓘(ℝ, E) f₀) (_ : criticalPoints 𝓘(ℝ, E) f₁), Type}
    [∀ x y, NormedAddCommGroup (E' x y)] [∀ x y, NormedSpace ℝ (E' x y)]
    [∀ x y, FiniteDimensional ℝ (E' x y)]
    [∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁), ChartedSpace (E' x y)
      ↥(range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ]
    (hE' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      finrank ℝ (E' x y) =
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat)
    (hface : ∀ (x z : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₀ z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₀ x)
      (hB : ∀ p, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y p ∈
        (range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
      (a : ↥(range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
      (ha : (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) ∈
        range fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
          hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y (r.1.val, r.2.val)),
      (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _
          ((mapsTo_codRestrict_morseContinuationSpaceSourceComp hc₀ x z y hB).mono_right
            (compl_subset_compl.2 (singleton_subset_iff.2 ha)))))
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
        ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ _ _)
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ (by omega) ≫
            cubicalHomologyKunnethPair ℤ _ _ _).hom (μ₀ x z ⊗ₜ ν z y))) =
        (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
            (TopPair.ofSubset ({a}ᶜ : Set ↥(range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)).map))
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
          (((TopPair.ofSubset ((range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :
                  Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x
                    y)))).cubicalHomologyδ ℤ
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat
            (by omega)).hom (ν x y)))
    (hface' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (w y : criticalPoints 𝓘(ℝ, E) f₁)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f₁ w : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x)
      (hB : ∀ p, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y p ∈
        (range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
      (a : ↥(range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)
      (ha : (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) ∈
        range fun r : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
          hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y (r.1.val, r.2.val)),
      (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _
          ((mapsTo_codRestrict_morseContinuationSpaceTargetComp hc₁ x w y hB).mono_right
            (compl_subset_compl.2 (singleton_subset_iff.2 ha)))))
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
        ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ _ _)
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ (by omega) ≫
            cubicalHomologyKunnethPair ℤ _ _ _).hom (ν x w ⊗ₜ μ₁ w y))) =
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1).negOnePow •
        (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
            (TopPair.ofSubset ({a}ᶜ : Set ↥(range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ)).map))
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat).hom
          (((TopPair.ofSubset ((range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :
                  Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x
                    y)))).cubicalHomologyδ ℤ
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat
            (by omega)).hom (ν x y))) :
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
        (fun x y ↦ ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ :
              Set (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))) ν := by
  have hIoo₀ (x y : criticalPoints 𝓘(ℝ, E) f₀) : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀) :=
    Ioo_subset_Iio_self.trans (hdense₀ x)
  have hIoo₁ (x y : criticalPoints 𝓘(ℝ, E) f₁) : Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁) :=
    Ioo_subset_Ioi_self.trans (hdense₁ y)
  -- The boundaries are compact manifolds of dimension `ind x - ind y - 1`.
  have (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
      CompactSpace ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ := by
    have := h₀.compactSpace_morseContinuationSpace (.id M) h₁ hf₀ hf₁
      (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x y
    rw [Subtype.range_coe, compl_compl]
    exact isCompact_iff_compactSpace.1
      (IsMorseSmale.isClosed_morseContinuationSpaceBoundary (φ := .id M) (hf₁ := hf₁) hc₀ hc₁ h₀
        h₁ hf₀ x y (hIoo₀ x) fun w ↦ hIoo₁ w y).isCompact
  have hκB (x z : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) (p) :
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y p ∈ (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ := by
    rw [Subtype.range_coe, compl_compl]
    exact morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hIoo₀ x z) p
  have hκ'B (x : criticalPoints 𝓘(ℝ, E) f₀) (w y : criticalPoints 𝓘(ℝ, E) f₁) (p) :
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y p ∈ (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ := by
    rw [Subtype.range_coe, compl_compl]
    exact morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hIoo₁ w y) p
  obtain ⟨T, hT⟩ := ContinuationChainSystem.exists_isRepresenting_of_faces
    (κ := fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
    (κ' := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z)
    (ν := ν) hS₀ hS₁ (E := E') hE'
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceSourceComp_assoc _ hX₁ hf₁ hc₀ x w z y a b d)
    (fun x w z y a b d ↦
      hX₀.morseContinuationSpaceTargetComp_sourceComp _ hX₁ hf₁ hc₀ hc₁ x w z y a b d)
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceTargetComp_assoc _ hX₁ hf₁ hc₁ x w z y a b d)
    (fun x z y _ _ ↦ hκB x z y) (fun x w y _ _ ↦ hκ'B x w y)
    (fun x z y ↦ range fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z y (r.1.val, r.2.val))
    (fun x w y ↦ range fun r :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w y (r.1.val, r.2.val))
    (fun x y _ ↦ dense_setOf_mem_range_morseContinuationSpaceSourceComp_or_targetComp h h₀ h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ x y)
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
    (fun x z y hyz hzx a ha ↦ hface x z y hyz hzx (hκB x z y) a ha)
    (fun x w y hyw hwx a ha ↦ hface' x w y hyw hwx (hκ'B x w y) a ha)
  exact ⟨T, hT⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Orientations of the continuation spaces of dimension at most one.** For
`ind y ≤ ind x ≤ ind y + 1`, the unbroken configurations from `x` to `y` carry an orientation in
degree `ind x - ind y`, identified in dimension zero with the orientation of the rigid
configurations by their signs, and in dimension one with an orientation `O` whose boundary
orientation is given by the signs of the broken configurations
(`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`). -/
private theorem exists_heq_continuationOrientation {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace G ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)]
    (hG : finrank ℝ G =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)) :
    ∃ τ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
        G ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
      (∀ h₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y,
        HEq τ (h.rigidContinuationOrientation (F := G) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀
          𝔬₁ h₀ (by rw [hG]; omega))) ∧
      ∀ h₁' : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1,
        ∃ O : HomologicalOrientation
            ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ G 1, HEq τ O ∧
          (∀ (b : criticalPoints 𝓘(ℝ, E) f₀)
            (hxb : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ b + 1)
            (u : hX₀.morseBrokenTrajectorySpace c₀ x b)
            (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ b y)
            (w : ↥((range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
            (w : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
              hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x b y (u, v) →
            (O.boundary (F := F) (by rw [hG]; omega) hj
                (by rw [Subtype.range_coe, Subtype.range_coe])
                (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
                  (hdense₁ y) h₁') rfl w).val =
              hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
                  (b, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀
                    (Ioo_subset_Iio_self.trans (hdense₀ x)) hxb u : M), (v.val.1.val.1 : M)) •
                (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
                  (ULift.up 1)) ∧
          ∀ (b : criticalPoints 𝓘(ℝ, E) f₁)
            (hby : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
            (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x b)
            (u : hX₁.morseBrokenTrajectorySpace c₁ b y)
            (a : ↥((range (Subtype.val :
              ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
                hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
            (a : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
              hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x b y (v, u) →
            (O.boundary (F := F) (by rw [hG]; omega) hj
                (by rw [Subtype.range_coe, Subtype.range_coe])
                (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
                  (hdense₁ y) h₁') rfl a).val =
              -(hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
                  (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁
                    (Ioo_subset_Ioi_self.trans (hdense₁ y)) hby u : M)) •
                (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set _) a).hom
                  (ULift.up 1)) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y ∨
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) with h₀' | h₁'
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 0 := by omega
    exact ⟨cast (congrArg _ e.symm) (h.rigidContinuationOrientation (F := G) (hf₁ := hf₁)
      (c₀ := c₀) (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁ h₀' (by rw [hG]; omega)), fun _ ↦ cast_heq _ _,
      fun _ ↦ by omega⟩
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 1 := by omega
    obtain ⟨O, hO⟩ := h.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul hf₀
      𝔬₀ 𝔬₁ h₀ h₁ hc₀ hc₁ (hdense₀ x) (hdense₁ y) h₁' (E₁ := G) (by rw [hG]; omega) (F := F)
    exact ⟨cast (congrArg _ e.symm) O, fun _ ↦ by omega, fun _ ↦ ⟨O, cast_heq _ _, hO⟩⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- Integral representing continuation chain systems in dimension at most one, for families of
subsets `B₀`, `B₁` and `A` equal to the boundaries of the trajectory spaces of `X₀` and of `X₁`
and of the continuation spaces, written as the complements of the ranges of the inclusions of their
unbroken parts: the form in which `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_faces`
consumes and produces them. -/
private theorem exists_isRepresenting_of_morseOrientation_compl_range
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {B₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))}
    (hB₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      (range (Subtype.val : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ →
        TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y)))ᶜ = B₀ x y)
    {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      ((TopPair.ofSubset (B₀ x y)).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
    (hS₀ : S₀.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) B₀ μ₀)
    (hsign₀ : ∀ (x z : criticalPoints 𝓘(ℝ, E) f₀)
      (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
      (u : hX₀.morseBrokenTrajectorySpace c₀ x z),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₀.chain x z 0) u =
        hX₀.trajectorySign (𝔬₀.chart x) (𝔬₀.chart z) (𝔬₀.orientation x) (𝔬₀.orientation z) hxz
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x))
            hxz u))
    {B₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))}
    (hB₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      (range (Subtype.val : ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ →
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y)))ᶜ = B₁ x y)
    {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      ((TopPair.ofSubset (B₁ x y)).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat}
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : S₁.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁) B₁ μ₁)
    (hsign₁ : ∀ (w y : criticalPoints 𝓘(ℝ, E) f₁)
      (hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (u : hX₁.morseBrokenTrajectorySpace c₁ w y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain w y 0) u =
        hX₁.trajectorySign (𝔬₁.chart w) (𝔬₁.chart y) (𝔬₁.orientation w) (𝔬₁.orientation y) hwy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y))
            hwy u))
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
          (uv : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain x y 0) uv =
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y)
              hxy (uv.val.1.val.1 : M) := by
  -- The proof applies `exists_isRepresenting_of_faces_compl_range`: it sets up the charts,
  -- open embeddings and collars of the continuation spaces, chooses their orientations `τ`
  -- (`exists_heq_continuationOrientation`) and the classes `ν` of these, and discharges the face
  -- conditions by `face_source` and `face_target`. The signed counts of the rigid configurations
  -- then come from `zeroEquiv_eq_pairSign_of_heq_rigidContinuationOrientation`.
  obtain rfl := funext₂ hB₀
  obtain rfl := funext₂ hB₁
  obtain rfl := funext₂ hA
  have hjB (x y : M) : (range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ =
      hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y := by
    rw [Subtype.range_coe, compl_compl]
  have (x y : M) := h₀.compactSpace_morseContinuationSpace (ContinuousMap.id M) h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x y
  -- The charts on the unbroken configurations and on the boundaries, the open embeddings of the
  -- unbroken configurations and the collars of the boundaries.
  let G (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
  let E' (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat)
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : ChartedSpace (G x y)
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ :=
    ((isMorseSmaleMap_id_iff.2 h).nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀
      contMDiff_id hf₁ c₀ c₁ fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : ChartedSpace (E' x y)
      ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ :=
    (by
      rw [hjB]
      exact h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁
        (fun x _ ↦ Ioo_subset_Iio_self.trans (hdense₀ x))
        (fun _ y ↦ Ioo_subset_Ioi_self.trans (hdense₁ y)) (hdense₀ x) (hdense₁ y)
        ((hind x y).trans (Nat.le_succ _)) fun _ ↦ by omega :
      Nonempty (ChartedSpace (E' x y) ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)).some
  have hG (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : finrank ℝ (G x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat :=
    finrank_euclideanSpace_fin
  have hj (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) : IsOpenEmbedding
      (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) :=
    IsOpen.isOpenEmbedding_subtypeVal
      (IsMorseSmale.isClosed_morseContinuationSpaceBoundary (φ := ContinuousMap.id M) (hf₁ := hf₁)
        hc₀ hc₁ h₀ h₁ hf₀ x y (fun _ ↦ Ioo_subset_Iio_self.trans (hdense₀ x))
        fun w ↦ Ioo_subset_Ioi_self.trans (hdense₁ y)).isOpen_compl
  have hcol (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
      IsCollared (Subtype.val : ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
            hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) :=
    (hjB x y).symm ▸ isCollared_morseContinuationSpaceBoundary_of_le_add_two h h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ ((hind x y).trans (Nat.le_succ _)) fun _ ↦ absurd (hind x y) (by omega)
  -- The orientations: the rigid configurations by their signs in dimension zero, an orientation
  -- whose boundary orientation is given by the signs of the broken configurations in dimension one.
  choose τ hτ using fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (hyx : manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) ↦
    exists_heq_continuationOrientation h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ hyx (hind x y)
      (F := E' x y) (hG x y) (hj x y)
  -- The classes: the relative fundamental classes of the orientations `τ`.
  let ν (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
      ((TopPair.ofSubset ((range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x
            y)))ᶜ)).cubicalChainComplex ℤ).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat :=
    if hyx : manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x then
      (τ x y hyx).cubicalFundamentalClassRel (hG x y) (hj x y)
        (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) (hcol x y) else 0
  have hν (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (hyx : manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
      ν x y = (τ x y hyx).cubicalFundamentalClassRel (hG x y) (hj x y)
        (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]) (hcol x y) :=
    dite_eq_left hyx
  obtain ⟨T, hT⟩ := exists_isRepresenting_of_faces_compl_range h h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ hS₀ hS₁ (ν := ν) (E' := E') (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x z y hyz hzx hB a ha ↦ by
      -- A face at the source: a rigid trajectory of `X₀` followed by a rigid configuration.
      have := hind x y
      have hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 := by
        omega
      have hzy : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ y := by omega
      obtain ⟨O, hτO, hO, -⟩ := (hτ x y (by omega)).2 (by omega)
      rw [hν z y hzy.ge, hν x y (by omega)]
      exact face_source h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ hxz hzy (by omega) (by omega)
        (by omega) (by omega)
        ((TwistingChainSystem.isRepresenting_iff _ _).1 hS₀ x z (by omega)) (hsign₀ x z hxz)
        (hG z y) (hG x y) (hj z y) (hj x y) (hcol z y) (hcol x y) (τ z y hzy.ge)
        ((hτ z y hzy.ge).1 hzy) O hO (τ x y (by omega)) hτO hB ha _)
    (fun x w y hyw hwx hB a ha ↦ by
      -- A face at the target: a rigid configuration followed by a rigid trajectory of `X₁`.
      have := hind x y
      have hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w := by omega
      have hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 := by
        omega
      obtain ⟨O, hτO, -, hO⟩ := (hτ x y (by omega)).2 (by omega)
      rw [hν x w hxw.ge, hν x y (by omega)]
      exact face_target h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ hxw hwy (by omega) (by omega)
        (by omega) (by omega)
        ((TwistingChainSystem.isRepresenting_iff _ _).1 hS₁ w y (by omega)) (hsign₁ w y hwy)
        (hG x w) (hG x y) (hj x w) (hj x y) (hcol x w) (hcol x y) (τ x w hxw.ge)
        ((hτ x w hxw.ge).1 hxw) O hO (τ x y (by omega)) hτO hB ha _)
  refine ⟨ν, fun x y hyx ↦ ?_, T, hT, fun x y hxy uv ↦ ?_⟩
  · rw [hν x y hyx]
    exact HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _
  · have hTxy := (ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y (by omega)
    rw [hν x y hxy.ge] at hTxy
    exact zeroEquiv_eq_pairSign_of_heq_rigidContinuationOrientation h h₀ h₁ hf₀ 𝔬₀ 𝔬₁ hxy
      (by rw [hG]; omega) (hj x y) _ (hcol x y) (by omega) (hG x y) (τ x y hxy.ge)
      ((hτ x y hxy.ge).1 hxy) hTxy uv

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Integral representing continuation chain systems in dimension at most one.** Let `X₀` and
`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
boundaryless manifold, forming a Morse–Smale pair, with orientations `𝔬₀` and `𝔬₁` of their
unstable manifolds, and record broken half-trajectories on countably many levels `c₀` and `c₁`
that avoid the critical values, with `c₀` dense below every critical value of `f₀` and `c₁` dense
above every critical value of `f₁`. Suppose that every continuation space `N(x, y)` along the
identity has dimension at most one, `ind x ≤ ind y + 1`, as for Morse functions on the circle.
Let `S₀` and `S₁` be twisting chain systems with integral coefficients on the trajectory spaces of
`X₀` and of `X₁` representing classes `μ₀` and `μ₁` relative to the boundaries, whose `0`-chains
give every trajectory between critical points of consecutive index its sign, such as those of
`IsMorseSmale.exists_isRepresenting_of_morseOrientation`.

Then every continuation space `N(x, y)` with `ind y ≤ ind x` has a fundamental class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); ℤ)` relative to its boundary, and some continuation chain
system from `S₀` to `S₁` with integral coefficients represents these classes and gives every rigid
continuation trajectory, from `x` to `y` with `ind x = ind y`, the sign of its end for `𝔬₀` and
`𝔬₁`: its `0`-chains are the coefficients of the integral continuation map
(`TauCeti.IsAdaptedPseudoGradient.signedPairMap`). This is the integral form of
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`, with the
orientations of the one-dimensional continuation spaces satisfying relation (5.11) of Barraud,
Damian, Humilière and Oancea on their faces
(`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`). -/
theorem exists_continuationChainSystem_isRepresenting_of_morseOrientation
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      ((TopPair.ofSubset (X := TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
        (hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
    (hS₀ : S₀.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀)
      (fun x y ↦ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y) μ₀)
    (hsign₀ : ∀ (x z : criticalPoints 𝓘(ℝ, E) f₀)
      (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
      (u : hX₀.morseBrokenTrajectorySpace c₀ x z),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₀.chain x z 0) u =
        hX₀.trajectorySign (𝔬₀.chart x) (𝔬₀.chart z) (𝔬₀.orientation x) (𝔬₀.orientation z) hxz
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x))
            hxz u))
    {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      ((TopPair.ofSubset (X := TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
        (hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat}
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : S₁.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁)
      (fun x y ↦ hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y) μ₁)
    (hsign₁ : ∀ (w y : criticalPoints 𝓘(ℝ, E) f₁)
      (hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (u : hX₁.morseBrokenTrajectorySpace c₁ w y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain w y 0) u =
        hX₁.trajectorySign (𝔬₁.chart w) (𝔬₁.chart y) (𝔬₁.orientation w) (𝔬₁.orientation y) hwy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y))
            hwy u)) :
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
          (uv : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain x y 0) uv =
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y)
              hxy (uv.val.1.val.1 : M) :=
  exists_isRepresenting_of_morseOrientation_compl_range h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀
    𝔬₁ hind (fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]) hS₀ hsign₀
    (fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]) hS₁ hsign₁
    fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]


end TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair
