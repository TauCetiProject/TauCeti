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
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `𝔬₀` and `𝔬₁` orient their unstable
manifolds. With coefficients in a ring whose only unit is `1`, such as `ZMod 2`, the continuation
spaces `N(x, y)` along the identity carry representing continuation chain systems
(`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing`). This file gives them with
integral coefficients, when every continuation space has dimension at most one,
`ind x ≤ ind y + 1`, as for two Morse functions on the circle
(`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`). Over `ℤ`
the fundamental classes are no longer unique, and the representing chains must carry the
orientations of the continuation spaces, which must satisfy on every face the relations of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`:

* in dimension zero the rigid continuation trajectories are oriented by the signs of their ends
  (`IsMorseSmalePair.rigidContinuationOrientation`), and the rigid trajectories of `X₀` and of `X₁`
  by their signs (`IsMorseSmale.rigidTrajectoryOrientation`);
* in dimension one the unbroken configurations carry an orientation whose boundary orientation is
  the sign `ε(u) ε(v)` times the class of the point at a configuration `u · v` broken at the
  source, and minus the sign `ε(v) ε(u)` times that class at a configuration `v · u` broken at the
  target
  (`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Orientation`).

The cross product of the classes of two points is the class of the pair
(`TauCeti.localHomologyCross_localHomologyPointClass_tmul`), so along a face at the source the
product orientation of the rigid pieces is the boundary orientation, with no sign, and along a face
at the target it is `(-1) ^ (ind x - ind w - 1) = -1` times it: the two relations of the existence
theorem. The twisting chain systems `S₀` and `S₁` at the two ends are any whose `0`-chains are the
signed counts of the rigid trajectories, such as those of
`IsMorseSmale.exists_isRepresenting_of_morseOrientation`; when every continuation space has
dimension at most one, so has `M`, every trajectory space is rigid, and such a chain system
represents the integral fundamental classes of the orientations by signs
(`IsMorseSmale.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff`).
The `0`-chains of the continuation chain system are then the signed counts of the rigid
continuation trajectories, the coefficients of the integral continuation map
(`TauCeti.IsAdaptedPseudoGradient.signedPairMap`).

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`.

## Main results

* `exists_continuationChainSystem_isRepresenting_of_morseOrientation`: in dimension at most one,
  integral fundamental classes of the continuation spaces relative to their boundaries are
  represented by a continuation chain system between any two integral twisting chain systems with
  the signed counts, and its `0`-chains are the signed counts of the rigid continuation
  trajectories.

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
open scoped ContDiff Manifold TensorProduct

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

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [Countable ι] in
include hf₀ hf₁ in
/-- If every continuation space along the identity has dimension at most one, so has `M`: the
Morse indices of two critical points of `f₀`, or of two critical points of `f₁`, differ by at most
one. A minimum of `f₁` has index `0`, which bounds the indices of `f₀` by `1`, and a maximum of
`f₀` has index `dim M`, which bounds the indices of `f₁` by one more than each of them. -/
private theorem morseIndex_le_add_one_of_forall_le_add_one
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) :
    (∀ x x' : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x' + 1) ∧
    ∀ y y' : criticalPoints 𝓘(ℝ, E) f₁,
      manifoldMorseIndex 𝓘(ℝ, E) f₁ y ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y' + 1 := by
  refine ⟨fun x _ ↦ ?_, fun y y' ↦ ?_⟩
  · -- A minimum of `f₁` is a critical point of index `0`.
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn ⟨(x : M), mem_univ _⟩
      hf₁.contMDiff.continuous.continuousOn
    have hm' : IsLocalMin f₁ m := hm.isLocalMin Filter.univ_mem
    have h0 := manifoldMorseIndex_eq_zero_of_isLocalMin
      ((hf₁.contMDiff m).of_le (by norm_cast)) BoundarylessManifold.isInteriorPoint hm'
    have hm₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ m + 1 :=
      hind x ⟨m, hm'.mem_criticalPoints BoundarylessManifold.isInteriorPoint⟩
    omega
  · -- A maximum of `f₀` is a critical point of index `dim M`.
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨(y : M), mem_univ _⟩
      hf₀.contMDiff.continuous.continuousOn
    have hm' : IsLocalMax f₀ m := hm.isLocalMax Filter.univ_mem
    have hmc : m ∈ criticalPoints 𝓘(ℝ, E) f₀ :=
      hm'.mem_criticalPoints BoundarylessManifold.isInteriorPoint
    have h0 := manifoldMorseIndex_eq_zero_of_isLocalMin (f := -f₀)
      ((contDiff_neg.contMDiff.contMDiffAt.comp m (hf₀.contMDiff m)).of_le (by norm_cast))
      BoundarylessManifold.isInteriorPoint hm'.neg
    have hsum := (hf₀.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hmc).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    have hm₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ m ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y' + 1 :=
      hind ⟨m, hmc⟩ y'
    have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f₁) (x := (y : M))
    omega

omit [Countable ι] in
/-- **A chain with the signed counts represents the fundamental class of the rigid
trajectories.** For `ind x = ind y + 1`, a chain of degree `0` of the trajectory space `L(x, y)`
giving every trajectory its sign `ε(w)` represents the cubical relative fundamental class of an
orientation identified with the orientation of the rigid trajectories by their signs, given in a
degree `d` equal to `0`. -/
private theorem isRepresentingChain_of_zeroEquiv_eq_trajectorySign_aux {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (hh : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ} (𝔬 : MorseOrientation f X)
    {x y : criticalPoints 𝓘(ℝ, E) f} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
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
    (e : HEq o (hh.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF))
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ}
    (ha : a ∈ cubicalChainGrading _ ℤ (-(d : ℤ)))
    (hsign : ∀ w : hX.morseBrokenTrajectorySpace c x y,
      NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hh.morseBrokenTrajectorySpaceEquivSlice hf hdense hxy w)) :
    IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol) := by
  subst hd
  obtain rfl := eq_of_heq e
  obtain ⟨a, rfl⟩ := exists_cubicalChainLof_eq ha 0 (by simp)
  refine (isRepresentingChain_iff _ _).2 ⟨a, rfl, ?_⟩
  -- Present the boundary by its own inclusion, as the rigid trajectories do.
  rw [← (hh.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF).cubicalFundamentalClassRel_congr
    hFd hj hjr hcol (by simp only [Subtype.range_coe])
    (hh.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le)]
  refine (hh.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf
    hdense 𝔬 hxy hF a).2 fun w ↦ ?_
  rw [← hsign w, cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]

omit [Countable ι] in
/-- The boundary of a trajectory space of index difference at most one, written as the complement
of the unbroken trajectories, is collared: it is empty. -/
private theorem isCollared_compl_range_morseBrokenTrajectorySpaceBoundary_aux {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (hh : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ} {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1) :
    IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y) := by
  rw [Subtype.range_coe (s := (hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ), compl_compl]
  exact hh.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy

/-- **One side of the existence theorem.** For a Morse–Smale pseudo-gradient whose critical points
have Morse indices differing by at most one, the rigid trajectories, oriented by their signs in
degree `ind x - ind y - 1`, have integral relative fundamental classes, and a twisting chain system
whose `0`-chains are the signed counts of the rigid trajectories represents them. -/
private theorem exists_heq_rigidTrajectoryOrientation_isRepresenting_aux {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (hh : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (𝔬 : MorseOrientation f X) [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hh.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
    {F : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
    [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)]
    [∀ x y, ChartedSpace (F x y) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    (hF : ∀ x y, finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    [∀ x y, CompactSpace (hX.morseBrokenTrajectorySpace c x y)] :
    ∃ σ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
          HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
            ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f) hyx
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1),
        HEq (σ x y hyx)
          (hh.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy (by rw [hF]; omega))) ∧
      S.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ)
        (fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) <
            manifoldMorseIndex 𝓘(ℝ, E) f x then
          (σ x y hyx).cubicalFundamentalClassRel (hF x y) (IsOpen.isOpenEmbedding_subtypeVal
            (hh.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
            (isCollared_compl_range_morseBrokenTrajectorySpaceBoundary_aux hh hf (hind x y))
          else 0) := by
  -- The orientations of the rigid trajectories by their signs, in degree `ind x - ind y - 1`.
  choose σ hσ using fun (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) ↦
    have e : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = 0 := by have := hind x y; omega
    (⟨cast (congrArg _ e.symm) (hh.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬
      (by have := hind x y; omega) (by rw [hF]; omega)), fun _ ↦ cast_heq _ _⟩ :
      ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
        ∀ hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1,
          HEq o (hh.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy
            (by rw [hF]; omega)))
  refine ⟨σ, hσ, (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hyx ↦ ?_⟩
  rw [dite_eq_left hyx]
  have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
    have := hind x y; omega
  refine isRepresentingChain_of_zeroEquiv_eq_trajectorySign_aux hh hf 𝔬 (hdense x y) hxy
    (by rw [hF]; omega) _ _ _ (by omega) (hF x y) (σ x y hyx) (hσ x y hyx hxy) ?_ (hS x y hxy)
  have := S.mem_graded x y
  rwa [show ((manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f x + 1) =
    -(((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat : ℤ) by
      omega] at this

omit [Countable ι] in
include h h₀ h₁ hf₀ in
/-- **A chain representing the fundamental class of the rigid continuation trajectories is their
signed count.** For `ind x = ind y`, a chain representing the cubical relative fundamental class of
an orientation identified with the orientation of the rigid continuation trajectories by their
signs, given in a degree `d` equal to `0`, gives every configuration `uv` the sign of its end. -/
private theorem zeroEquiv_eq_pairSign_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    (hG : finrank ℝ G = 0)
    [CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)]
    (hj : IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    (hjr : range (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
      hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
        (range (Subtype.val : ↥(range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
              hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))
    {d : ℕ} (hd : d = 0) (hGd : finrank ℝ G = d)
    (o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      G d)
    (e : HEq o (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      hf₀ 𝔬₀ 𝔬₁ hxy hG))
    {a : normalizedCubicalChainAlgebra
      (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y)) ℤ}
    (ha : IsRepresentingChain a (o.cubicalFundamentalClassRel hGd hj hjr hcol))
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) uv =
      hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
        (uv.val.1.val.1 : M) := by
  subst hd
  obtain rfl := eq_of_heq e
  have hB := (isMorseSmaleMap_id_iff.2 h).morseContinuationSpaceBoundary_eq_empty (φ := .id M) h₀
    h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hxy.le
  -- Present the boundary, which is empty, by its own inclusion, as the rigid configurations do.
  rw [← (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      hf₀ 𝔬₀ 𝔬₁ hxy hG).cubicalFundamentalClassRel_congr hGd hj
    hjr hcol (by simp only [Subtype.range_coe])
    (@isCollared_of_isEmpty _ _ _ _ (Set.isEmpty_coe_sort.2 hB)
      (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y) →
        TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))),
    isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff hf₀
    𝔬₀ 𝔬₁ hxy hG h₀ h₁ a).1 ha uv

omit [Countable ι] in
/-- In dimensions zero and one, an orientation of the unbroken configurations in degree
`ind x - ind y`: the orientation of the rigid continuation trajectories by their signs in
dimension zero, and a given orientation `O` in dimension one, up to the equality of degrees. -/
private theorem exists_heq_rigidContinuationOrientation_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ]
    (hG : finrank ℝ G =
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
    (O : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 →
      HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ G
        1) :
    ∃ o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
        G ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat,
      (∀ h₀' : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y,
        HEq o (h.rigidContinuationOrientation (F := G) (hf₁ := hf₁) (c₀ := c₀)
          (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁ h₀' (by rw [hG]; omega))) ∧
      (∀ h₁' : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1,
        HEq o (O h₁')) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y ∨
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) with h₀' | h₁'
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 0 := by omega
    exact ⟨cast (congrArg _ e.symm) (h.rigidContinuationOrientation (F := G) (hf₁ := hf₁) (c₀ := c₀)
          (c₁ := c₁) hf₀ 𝔬₀ 𝔬₁ h₀'
      (by rw [hG]; omega)), fun _ ↦ cast_heq _ _, fun h₁' ↦ by omega⟩
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat = 1 := by omega
    exact ⟨cast (congrArg _ e.symm) (O h₁'), fun h₀' ↦ by omega, fun _ ↦ cast_heq _ _⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The face relation at the source in dimension one.** Let `ind x = ind z + 1` and
`ind z = ind y`, and let `o` orient the unbroken configurations from `x` to `y` so that its
boundary orientation at each configuration `u · v` broken at the source is its sign `ε(u) ε(v)`
times the class of the point. Along the face of `z`, the product of the orientations of the rigid
trajectories and of the rigid continuation trajectories by their signs is then the boundary
orientation of `o`. The orientations are given in degrees `a`, `b` and `d` equal to `0`, `0` and
`1`, the form in which the existence theorem asks for them. -/
private theorem face_eq_boundary_aux {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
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
    (o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      F₃ 1)
    (ho : ∀ (a : criticalPoints 𝓘(ℝ, E) f₀)
        (hxa : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
        (u : hX₀.morseBrokenTrajectorySpace c₀ x a)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ a y)
        (w : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (w : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x a y (u, v) →
        (o.boundary (F := F) hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
              (hdense₁ y) hxy) rfl w).val =
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (a, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀
                (Ioo_subset_Iio_self.trans (hdense₀ x)) hxa u : M), (v.val.1.val.1 : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
              (ULift.up 1))
    {a b d : ℕ} (ha : a = 0) (hb : b = 0) (hd : d = 1)
    (o₁ : HomologicalOrientation ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ F₁ a)
    (o₂ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z y)ᶜ
      F₂ b)
    (o₃ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      F₃ d)
    (e₁ : HEq o₁ (h₀.rigidTrajectoryOrientation hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x)) 𝔬₀
      hxz hF₁))
    (e₂ : HEq o₂ (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      hf₀ 𝔬₀ 𝔬₁ hzy hF₂))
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
  -- The boundary orientation of `o` there is the sign of the configuration broken at the source.
  rw [o₃.boundary_congr hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y) hxy)
      hab _ hcol,
    ho z hxz r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    sourceBrokenPairSign_of_morseIndex_eq hxz hzy]
  rfl

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The face relation at the target in dimension one.** Let `ind x = ind w` and
`ind w = ind y + 1`, and let `o` orient the unbroken configurations from `x` to `y` so that its
boundary orientation at each configuration `v · u` broken at the target is minus its sign
`ε(v) ε(u)` times the class of the point. Along the face of `w`, the product of the orientations
of the rigid continuation trajectories and of the rigid trajectories by their signs is then
`(-1) ^ (ind x - ind w - 1)` times the boundary orientation of `o`. -/
private theorem face_eq_negOnePow_smul_boundary_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwy : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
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
    (o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      F₃ 1)
    (ho : ∀ (b : criticalPoints 𝓘(ℝ, E) f₁)
        (hby : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x b)
        (u : hX₁.morseBrokenTrajectorySpace c₁ b y)
        (q : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ)),
        (q : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x y) =
          hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x b y (v, u) →
        (o.boundary (F := F) hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x)
              (hdense₁ y) hxy) rfl q).val =
          -(hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ x y
              (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁
                (Ioo_subset_Ioi_self.trans (hdense₁ y)) hby u : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({q} : Set _) q).hom
              (ULift.up 1)))
    {a b d : ℕ} (ha : a = 0) (hb : b = 0) (hd : d = 1)
    (o₁ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ
      F₁ a)
    (o₂ : HomologicalOrientation ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ F₂ b)
    (o₃ : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ
      F₃ d)
    (e₁ : HEq o₁ (h.rigidContinuationOrientation (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      hf₀ 𝔬₀ 𝔬₁ hxw hF₁))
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
  -- The boundary orientation of `o` there is minus the sign of the configuration broken at the
  -- target, and `ind x - ind w - 1 = -1`.
  rw [o₃.boundary_congr hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ (hdense₀ x) (hdense₁ y) hxy)
      hab _ hcol,
    ho w hwy r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    targetBrokenPairSign_of_morseIndex_eq hxw hwy,
    show ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ w - 1) = -1 by
      omega]
  -- The sign algebra: `(-1) • -(ε • c) = ε • c`.
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, neg_neg]
  rfl

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The boundary of a continuation space of dimension at most one, written as the complement of
the unbroken configurations, is collared
(`IsMorseSmalePair.isCollared_morseContinuationSpaceBoundary_of_le_add_two`). -/
private theorem isCollared_compl_range_continuation_aux
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) :
    IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) := by
  rw [Subtype.range_coe (s := (hX₀.morseContinuationSpaceBoundary _ hX₁ hf₁ c₀ c₁ x y)ᶜ),
    compl_compl]
  exact h.isCollared_morseContinuationSpaceBoundary_of_le_add_two h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
    (hxy.trans (Nat.le_succ _)) fun hxy' ↦ absurd hxy (by omega)

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The boundary of a continuation space of dimension at most one, written as the complement of
the unbroken configurations, is a manifold of dimension `0`. -/
private theorem nonempty_chartedSpace_compl_range_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) ↥(range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)))ᶜ) := by
  rw [Subtype.range_coe, compl_compl]
  exact h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁
    (fun x y ↦ Ioo_subset_Iio_self.trans (hdense₀ x))
    (fun x y ↦ Ioo_subset_Ioi_self.trans (hdense₁ y)) (hdense₀ x) (hdense₁ y)
    (hxy.trans (Nat.le_succ _)) fun _ ↦ by omega

omit [Countable ι] in
/-- Composition at the source lands in the boundary, written as the complement of the unbroken
configurations. -/
private theorem morseContinuationSpaceSourceComp_mem_compl_range_aux
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) {x z : criticalPoints 𝓘(ℝ, E) f₀}
    (hxz : Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀)) (y : criticalPoints 𝓘(ℝ, E) f₁) (p) :
    hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x z y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ := by
  rw [Subtype.range_coe, compl_compl]
  exact morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ hxz p

omit [Countable ι] in
/-- Composition at the target lands in the boundary, written as the complement of the unbroken
configurations. -/
private theorem morseContinuationSpaceTargetComp_mem_compl_range_aux
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x) (x : criticalPoints 𝓘(ℝ, E) f₀)
    {w y : criticalPoints 𝓘(ℝ, E) f₁} (hwy : Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) (p) :
    hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x w y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
          hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))ᶜ := by
  rw [Subtype.range_coe, compl_compl]
  exact morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ hwy p

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The unbroken configurations are open in a continuation space. -/
private theorem isOpenEmbedding_subtypeVal_compl_aux (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E) f₁) :
    IsOpenEmbedding (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ →
        hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) :=
  IsOpen.isOpenEmbedding_subtypeVal
    (IsMorseSmale.isClosed_morseContinuationSpaceBoundary (φ := ContinuousMap.id M) (hf₁ := hf₁)
      hc₀ hc₁ h₀ h₁ hf₀ x y (fun _ ↦ Ioo_subset_Iio_self.trans (hdense₀ x))
      fun _ ↦ Ioo_subset_Ioi_self.trans (hdense₁ y)).isOpen_compl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The indices along a face at the source of a continuation space of dimension at most one. -/
private theorem morseIndex_eq_of_sourceFace_aux {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (hyz : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z)
    (hzx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ y ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 := by
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The indices along a face at the target of a continuation space of dimension at most one. -/
private theorem morseIndex_eq_of_targetFace_aux {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w y : criticalPoints 𝓘(ℝ, E) f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
    (hyw : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwx : (manifoldMorseIndex 𝓘(ℝ, E) f₁ w : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1 := by
  omega

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- Integral representing continuation chain systems in dimension at most one, for any family of
subsets `A` equal to the boundaries of the continuation spaces written as the complements of the
ranges of the inclusions of their unbroken parts, the form in which
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation` produces them. -/
private theorem exists_isRepresenting_of_morseOrientation_compl_range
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
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x)) hxy
            w))
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₁)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₁ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (w : hX₁.morseBrokenTrajectorySpace c₁ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain x y 0) w =
        hX₁.trajectorySign (𝔬₁.chart x) (𝔬₁.chart y) (𝔬₁.orientation x) (𝔬₁.orientation y) hxy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y)) hxy
            w))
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
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
              (uv.val.1.val.1 : M) := by
  -- The proof applies `ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`: it
  -- sets up the manifold structures and collars, chooses the orientations, and discharges the face
  -- conditions by `face_eq_boundary_aux` and `face_eq_negOnePow_smul_boundary_aux`.
  obtain rfl := funext₂ hA
  obtain ⟨hind₀, hind₁⟩ := morseIndex_le_add_one_of_forall_le_add_one hf₀ (hf₁ := hf₁) hind
  have hIoo₀ (x y : criticalPoints 𝓘(ℝ, E) f₀) : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀) :=
    Ioo_subset_Iio_self.trans (hdense₀ x)
  have hIoo₁ (x y : criticalPoints 𝓘(ℝ, E) f₁) : Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁) :=
    Ioo_subset_Ioi_self.trans (hdense₁ y)
  have (x y : M) := h₀.compactSpace_morseContinuationSpace (ContinuousMap.id M) h₁ hf₀ hf₁
    (c₀ := c₀) (c₁ := c₁) (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x y
  have := h₀.compactSpace_morseBrokenTrajectorySpace hf₀ hc₀
  have := h₁.compactSpace_morseBrokenTrajectorySpace hf₁ hc₁
  -- The unbroken trajectories of `X₀` and of `X₁`, rigid, and their boundaries, empty.
  let (x y : criticalPoints 𝓘(ℝ, E) f₀) :=
    (h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hIoo₀
      (x := x) (y := y) (d := ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat) fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f₁) :=
    (h₁.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hIoo₁
      (x := x) (y := y) (d := ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat) fun _ ↦ by omega).some
  obtain ⟨σ₀, hσ₀, hS₀'⟩ := exists_heq_rigidTrajectoryOrientation_isRepresenting_aux h₀ hf₀ hc₀
    hIoo₀ 𝔬₀ hind₀ hS₀ fun _ _ ↦ finrank_euclideanSpace_fin
  obtain ⟨σ₁, hσ₁, hS₁'⟩ := exists_heq_rigidTrajectoryOrientation_isRepresenting_aux h₁ hf₁ hc₁
    hIoo₁ 𝔬₁ hind₁ hS₁ fun _ _ ↦ finrank_euclideanSpace_fin
  -- The unbroken continuation configurations, a manifold of dimension `ind x - ind y`, and the
  -- boundaries, discrete.
  have hj := isOpenEmbedding_subtypeVal_compl_aux h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (hf₁ := hf₁)
    (c₀ := c₀) (c₁ := c₁)
  let G (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat)
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
      ChartedSpace (G x y)
        ↥(hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)ᶜ :=
    ((isMorseSmaleMap_id_iff.2 h).nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀
      contMDiff_id hf₁ c₀ c₁ (p := (x : M)) (r := (y : M)) fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :=
    (nonempty_chartedSpace_compl_range_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (hf₁ := hf₁)
      (hind x y)).some
  -- In dimension one, an orientation whose boundary orientation is given by the signs of the
  -- broken configurations.
  choose O hO using fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1) ↦
      h.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul hf₀ 𝔬₀ 𝔬₁ h₀ h₁
        hc₀ hc₁ (hdense₀ x) (hdense₁ y) hxy (E₁ := G x y) (F := EuclideanSpace ℝ (Fin 0))
        (by rw [finrank_euclideanSpace_fin]; omega)
  -- The orientations: the rigid continuation trajectories by their signs in dimension zero, and
  -- `O` in dimension one, so that the faces satisfy the relations of the existence theorem.
  choose τ hτ₀ hτ₁ using fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x) ↦
    h.exists_heq_rigidContinuationOrientation_aux hf₀ 𝔬₀ 𝔬₁ (hind x y) hyx
      finrank_euclideanSpace_fin (O x y)
  obtain ⟨T, hT⟩ := ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ hX₀.morseBrokenTrajectorySpace c₀ x y)
    (M' := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ hX₁.morseBrokenTrajectorySpace c₁ x y)
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y)
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) (ι' := hX₁.morseBrokenTrajectorySpaceComp hc₁)
    (S := S₀) (S' := S₁)
    (o := fun _ _ ↦ Subtype.val) (o' := fun _ _ ↦ Subtype.val) (j := fun _ _ ↦ Subtype.val)
    (F := fun x y ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
    (F' := fun x y ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat))
    (G := G) (E := fun _ _ ↦ EuclideanSpace ℝ (Fin 0))
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₀.isClosed_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hIoo₀ x y).isOpen_compl)
    (fun x y _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ isCollared_compl_range_morseBrokenTrajectorySpaceBoundary_aux h₀ hf₀ (hind₀ x y))
    σ₀
    (fun x y hyx ↦ by exact dite_eq_left hyx) hS₀'
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₁.isClosed_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hIoo₁ x y).isOpen_compl)
    (fun x y _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ isCollared_compl_range_morseBrokenTrajectorySpaceBoundary_aux h₁ hf₁ (hind₁ x y))
    σ₁
    (fun x y hyx ↦ by exact dite_eq_left hyx) hS₁'
    hj (fun x y _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ by rw [finrank_euclideanSpace_fin]; have := hind x y; omega)
    (fun x y _ ↦ isCollared_compl_range_continuation_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀
      hdense₁ (hind x y)) τ
    (ν := fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x then
      (τ x y hyx).cubicalFundamentalClassRel finrank_euclideanSpace_fin (hj x y)
        (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
        (isCollared_compl_range_continuation_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
          (hind x y)) else 0)
    (fun x y hyx ↦ dite_eq_left hyx)
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceSourceComp_assoc _ hX₁ hf₁ hc₀ x w z y a b d)
    (fun x w z y a b d ↦
      hX₀.morseContinuationSpaceTargetComp_sourceComp _ hX₁ hf₁ hc₀ hc₁ x w z y a b d)
    (fun x w z y a b d ↦ hX₀.morseContinuationSpaceTargetComp_assoc _ hX₁ hf₁ hc₁ x w z y a b d)
    (fun x z y _ _ p ↦ morseContinuationSpaceSourceComp_mem_compl_range_aux hc₀ (hIoo₀ x z) y p)
    (fun x w y _ _ p ↦ morseContinuationSpaceTargetComp_mem_compl_range_aux hc₁ x (hIoo₁ w y) p)
    (fun x z y _ _ ↦ isOpenEmbedding_codRestrict_morseContinuationSpaceSourceComp h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁
      x z y _)
    (fun x w y _ _ ↦ isOpenEmbedding_codRestrict_morseContinuationSpaceTargetComp h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁
      x w y _)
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
      obtain ⟨hxz, hzy, hxy⟩ := morseIndex_eq_of_sourceFace_aux (hind x y) hyz hzx
      exact face_eq_boundary_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ hxz hzy hxy
        (F := EuclideanSpace ℝ (Fin 0)) (by rw [finrank_euclideanSpace_fin]; omega)
        (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; omega)
        (hj x y)
        (isCollared_compl_range_continuation_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (hind x y))
        (O x y hxy) (hO x y hxy).1
        (by omega) (by omega) (by omega) (σ₀ x z hzx) (τ z y hyz) (τ x y (by omega))
        (hσ₀ x z hzx hxz) (hτ₀ z y hyz hzy) (hτ₁ x y _ hxy) finrank_euclideanSpace_fin (by omega)
        (morseContinuationSpaceSourceComp_mem_compl_range_aux hc₀ (hIoo₀ x z) y) _ r)
    (fun x w y hyw hwx r ↦ by
      obtain ⟨hxw, hwy, hxy⟩ := morseIndex_eq_of_targetFace_aux (hind x y) hyw hwx
      exact face_eq_negOnePow_smul_boundary_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁ hxw hwy
        hxy (F := EuclideanSpace ℝ (Fin 0)) (by rw [finrank_euclideanSpace_fin]; omega)
        (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; omega)
        (hj x y)
        (isCollared_compl_range_continuation_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (hind x y))
        (O x y hxy) (hO x y hxy).2
        (by omega) (by omega) (by omega) (τ x w hwx) (σ₁ w y hyw) (τ x y (by omega))
        (hτ₀ x w hwx hxw) (hσ₁ w y hyw hwy) (hτ₁ x y _ hxy) finrank_euclideanSpace_fin (by omega)
        (morseContinuationSpaceTargetComp_mem_compl_range_aux hc₁ x (hIoo₁ w y)) _ r)
  refine ⟨_, fun x y hyx ↦ ?_, T, hT, fun x y hxy uv ↦ ?_⟩
  · rw [dite_eq_left (Nat.cast_le.2 hyx)]
    exact HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _
  · have hT' := (ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y (by omega)
    rw [dite_eq_left (by omega)] at hT'
    exact zeroEquiv_eq_pairSign_aux h h₀ h₁ hf₀ 𝔬₀ 𝔬₁ hxy
      (by rw [finrank_euclideanSpace_fin]; omega) (hj x y)
      (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
      (isCollared_compl_range_continuation_aux h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
        (hind x y)) (by omega) finrank_euclideanSpace_fin (τ x y (by omega)) (hτ₀ x y _ hxy) hT' uv


include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Integral representing continuation chain systems in dimension at most one.** Let `X₀` and
`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
boundaryless manifold, forming a Morse–Smale pair, record broken half-trajectories on countably
many levels `c₀` and `c₁` that avoid the critical values, with `c₀` dense below every critical
value of `f₀` and `c₁` dense above every critical value of `f₁`, and let `𝔬₀` and `𝔬₁` orient the
unstable manifolds. Suppose that every continuation space `N(x, y)` along the identity has
dimension at most one, `ind x ≤ ind y + 1`, as for Morse functions on the circle, and let `S₀` and
`S₁` be twisting chain systems with integral coefficients on the trajectory spaces of `X₀` and of
`X₁` whose `0`-chains are the signed counts of the rigid trajectories, such as those of
`IsMorseSmale.exists_isRepresenting_of_morseOrientation`.

Then every continuation space `N(x, y)` with `ind y ≤ ind x` has a fundamental class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); ℤ)` relative to its boundary, and some continuation chain
system from `S₀` to `S₁` with integral coefficients represents these classes and gives every
rigid continuation trajectory `uv` the sign of its end for `𝔬₀` and `𝔬₁`: its `0`-chains are the
coefficients of the integral continuation map. This is the integral counterpart of
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`, which works over a
ring whose only unit is `1`. -/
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
          (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans (hdense₀ x)) hxy
            w))
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
    (hS₁ : ∀ (x y : criticalPoints 𝓘(ℝ, E) f₁)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₁ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y + 1)
      (w : hX₁.morseBrokenTrajectorySpace c₁ x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S₁.chain x y 0) w =
        hX₁.trajectorySign (𝔬₁.chart x) (𝔬₁.chart y) (𝔬₁.orientation x) (𝔬₁.orientation y) hxy
          (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ (Ioo_subset_Ioi_self.trans (hdense₁ y)) hxy
            w)) :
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
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) ν ∧
        ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
          (uv : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain x y 0) uv =
            hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
              (uv.val.1.val.1 : M) :=
  exists_isRepresenting_of_morseOrientation_compl_range h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ 𝔬₀ 𝔬₁
    hind hS₀ hS₁ fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair
