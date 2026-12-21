/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing

/-!
# The shriek map of a point on the Hopf fibration

Let `φ : M → S²` be a Morse–Smale map from a compact boundaryless manifold carrying a Morse
function `f₀` such that `-f₀` has a single critical point `x_max`, as for the inclusion
`i : {b} → S²` of a point, so that the DG Morse Umkehr map along `φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) is the shriek map
`i_! : H_*(S²; 𝓕) → H_{* - 2}(i^* 𝓕)`. Let `f₁ = sphereHeight w` be the height function of `S²`,
so that `-f₁` is the height function of the opposite pole `-w`, and take as coefficients the DG
local system `𝓕 = C_*(F')` of the Hopf map `S³ → S²` (`TauCeti.fibrationLocalSystem`), where `F'`
is the fibre over the pole `b` of its Moore-path replacement.

The DG Morse homology of `-f₁` with coefficients in `𝓕` plays the part of the homology of `S³`,
and in degree `-3`, which plays the part of `H₃(S³)`, the component at the maximum is an
isomorphism onto `H₁(F')`, the homology of the circle fibre
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_hopfSphere2`). The component at the
maximum detects the shriek map of a point
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`),
for a continuation chain system `T` representing fundamental classes of the continuation spaces.
So in degree `-3` the shriek map kills no nonzero class
(`IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_hopfSphere2`): every nonzero class of
degree `-3` lives over the fundamental class of `S²`, in the sense of Barraud, Damian, Humilière and
Oancea (Definition 2.3). Over a nontrivial ring, a generator of degree `-3`, playing the part of
`[S³]`, whose component at the maximum is the class `[S¹]` of the fibre exists and lives over the
fundamental class
(`exists_coe_dgMorseMaxComponent_eq_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero_hopfSphere2`,
in the same namespace). This is the DG Morse form of the statement that `[S³]` lives over
`[S²]`, whose topological form is `TauCeti.IsFundamentalClass.livesOverFundamentalClass_hopfHom`;
the generator is not identified here with the fundamental class of `S³`.
The value `i_![S³] = [S¹]` itself is not computed here: it reads the DG Morse homology of the point
as `H(𝓕)` and needs the action on `H₁(F')` of the class of the entry of the cochain continuation
cocycle between the minima, which multiplies the component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`).

The computations of `TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Basic` are made for the height
function `sphereHeight v` itself, while the shriek map reads the DG Morse complex of `-f₁`. They
are transported here to any function equal to a height function.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_hopfSphere2`: in degree `-3`, the shriek map of a
  point kills exactly the zero class of the DG Morse homology of `S²` with coefficients in the DG
  local system of the Hopf fibration.
* `exists_coe_dgMorseMaxComponent_eq_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero_hopfSphere2`: a
  class of degree `-3` playing the part of `[S³]`, whose component at the maximum is the class
  `[S¹]` of the fibre, lives over the fundamental class of `S²`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Proposition 2.5 and
  Remark 2.10).
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set Module HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

/-- The unit sphere of `ℝ³` is a manifold modelled on `ℝ²`. -/
local instance morseDGSphereHopfUmkehrFinrank :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace IsAdaptedPseudoGradient

/-! ### The Hopf computation for a function equal to a height function -/

section HeightFunction

variable {v : Sphere2} {h : Fintype.card (Fin 3) = 0 + 3} {g : Sphere2 → ℝ}
  {X : (x : Sphere2) → TangentSpace (𝓡 2) x} {hX : IsAdaptedPseudoGradient g X}
  {hg : IsMorse (𝓡 2) g} {κ : Type} {c : κ → ℝ} {hc : ∀ i (x : criticalPoints (𝓡 2) g), c i ≠ g x}
  {hdense : ∀ x y : criticalPoints (𝓡 2) g, Ioo (g y) (g x) ⊆ closure (range c)}
  [Fintype (criticalPoints (𝓡 2) g)] {k : Type} [CommRing k] {θ : C(Sphere2, Sphere2)}
  {hθ : ∀ x : criticalPoints (𝓡 2) g, θ x = spherePolePoint h}
  {S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 2) g ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 2) g ↦ (manifoldMorseIndex (𝓡 2) g x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k}
  {xmax : criticalPoints (𝓡 2) g}
  (hxmax : manifoldMorseIndex (𝓡 2) g xmax = finrank ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The DG local system `C_*(F')` of the Hopf map at the pole. -/
local notation "𝓕" => fibrationLocalSystem k hopfSphere2 (spherePolePoint h)

include hxmax in
/-- **The component at the maximum is an isomorphism in degree `-3`** for any function `g` equal
to a height function on `S²`, with coefficients in the DG local system of the Hopf fibration:
`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_hopfSphere2`, read through the
equation `g = sphereHeight v`. -/
private theorem bijective_dgMorseMaxComponent_hopfSphere2_of_eq (hgv : g = sphereHeight v) :
    Function.Bijective (hX.dgMorseMaxComponent hg hdense hθ hc S 𝓕 hxmax (-3)) := by
  subst hgv
  have hp : (xmax : Sphere2) = v := congrArg Subtype.val
    (eq_of_manifoldMorseIndex_sphereHeight_eq (p := ⟨v, mem_criticalPoints_sphereHeight_iff.2
      (Or.inl rfl)⟩) rfl two_ne_zero (hxmax.trans finrank_euclideanSpace_fin))
  exact bijective_dgMorseMaxComponent_hopfSphere2 hp
    (q := ⟨-v, mem_criticalPoints_sphereHeight_iff.2 (Or.inr rfl)⟩) rfl

include hxmax in
/-- **The generator of degree `-3`** for any function `g` equal to a height function on `S²`, with
coefficients in the DG local system of the Hopf fibration: some class of degree `-3` has as
component at the maximum the class of `x₀ · x`, the attaching cycle `x` of the top cell of `S²`
acting on a point `x₀` of the fibre, which generates `H₁(F')`. -/
private theorem exists_coe_dgMorseMaxComponent_eq_hopfSphere2_of_eq (hgv : g = sphereHeight v)
    (x₀ : MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)) :
    ∃ α : (hX.dgMorseComplex hg hdense hθ hc S 𝓕).homology (-3),
      (hX.dgMorseMaxComponent hg hdense hθ hc S 𝓕 hxmax (-3) α :
          (DGRightModuleCat.isDGRightModule 𝓕).Cohomology) =
        Submodule.Quotient.mk ⟨op (sphereAttachingChain h k) •
            cubicalChainModuleLof (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))
              (MooreLoopSpace Sphere2 (spherePolePoint h)) k 0
              (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀)),
          (DGRightModuleCat.isDGRightModule 𝓕).mem_cycles.2
            ((DGRightModuleCat.isDGRightModule 𝓕).map_op_smul_eq_zero_of_map_eq_zero
              (cubicalChainDifferential_sphereAttachingChain h k)
              (cubicalChainModuleDifferential_lof_zero _))⟩ := by
  subst hgv
  have hp : (xmax : Sphere2) = v := congrArg Subtype.val
    (eq_of_manifoldMorseIndex_sphereHeight_eq (p := ⟨v, mem_criticalPoints_sphereHeight_iff.2
      (Or.inl rfl)⟩) rfl two_ne_zero (hxmax.trans finrank_euclideanSpace_fin))
  set q : criticalPoints (𝓡 2) (sphereHeight v) :=
    ⟨-v, mem_criticalPoints_sphereHeight_iff.2 (Or.inr rfl)⟩
  obtain ⟨u, huT, hDu, hup⟩ := exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2
    (hX := hX) (hdense := hdense) (hθ := hθ) (S := S) hp (q := q) rfl x₀
  -- The vector `u`, as a cycle of degree `-3` of the DG Morse complex.
  set U := (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _)
    (TwistingCocycle.twisting _) (DGRightModuleCat.isDGRightModule 𝓕) (-3)).symm ⟨u, huT⟩
  have hUe : (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _)
      (TwistingCocycle.twisting _) (DGRightModuleCat.isDGRightModule 𝓕) (-3) U :
      criticalPoints (𝓡 2) (sphereHeight v) → 𝓕) = u := by
    rw [LinearEquiv.apply_symm_apply]
  have hdU : ((hX.dgMorseComplex hg hdense hθ hc S 𝓕).d (-3) (-3 + 1)).hom U = 0 :=
    (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl U).2 (by rw [hUe, hDu])
  exact ⟨_, coe_dgMorseMaxComponent_homologyπ_hopfSphere2 hp x₀ U hdU (by rw [hUe, hup])⟩

end HeightFunction

/-! ### The shriek map of a point -/

section Shriek

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ : M → ℝ} {w : Sphere2} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : Sphere2) → TangentSpace (𝓡 2) x} {ι : Type} [Countable ι]

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, Sphere2)}
  {hX₁ : IsAdaptedPseudoGradient (sphereHeight w) X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints (𝓡 2) (sphereHeight w)), c₁ i ≠ sphereHeight w x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints (𝓡 2) (sphereHeight w),
    Ioo (sphereHeight w y) (sphereHeight w x) ⊆ closure (range c₁))

variable {h : Fintype.card (Fin 3) = 0 + 3}
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀) {θ : C(Sphere2, Sphere2)}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = spherePolePoint h)
  (hθ : ∀ x : criticalPoints (𝓡 2) (sphereHeight w), θ x = spherePolePoint h)
  (g : C(Y₀, Sphere2)) (hg : g x₀ = spherePolePoint h) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {k : Type} [CommRing k] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints (𝓡 2) (sphereHeight w))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints (𝓡 2) (-sphereHeight w))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
  {S₁ : TwistingChainSystem (fun x : criticalPoints (𝓡 2) (sphereHeight w) ↦
    (manifoldMorseIndex (𝓡 2) (sphereHeight w) x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints (𝓡 2) (sphereHeight w)) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ (isMorse_sphereHeight w) hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints (𝓡 2) (sphereHeight w)) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ (isMorse_sphereHeight w) hc₁ x y z) S₀ S₁)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints (𝓡 2) (-sphereHeight w)}
  (hzmax : manifoldMorseIndex (𝓡 2) (-sphereHeight w) zmax =
    finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints (𝓡 2) (sphereHeight w)),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x
        y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex (𝓡 2) (sphereHeight w) y).toNat}

/-- The DG local system `C_*(F')` of the Hopf map at the pole. -/
local notation "𝓕" => fibrationLocalSystem k hopfSphere2 (spherePolePoint h)

/-- The levels of `-f₁`, dense between its critical values. -/
local notation "𝔡" => fun x y ↦ Ioo_neg_apply_subset_closure_range_neg hdense₁
  (Set.equivOfEq criticalPoints_neg x) y

/-- The map `θ` sends the critical points of `-f₁` to the pole. -/
local notation "𝔱" => fun x ↦ hθ (Set.equivOfEq criticalPoints_neg x)

/-- The DG Morse complex of `-f₁` with coefficients in the DG local system of the Hopf map. -/
local notation "𝔇" => IsAdaptedPseudoGradient.dgMorseComplex
  (IsAdaptedPseudoGradient.neg hX₁ (isMorse_sphereHeight w)) (IsMorse.neg (isMorse_sphereHeight w))
  𝔡 𝔱 (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
  (IsAdaptedPseudoGradient.negMorseTwistingChainSystem hX₁ (isMorse_sphereHeight w) hc₁ S₁) 𝓕

/-- The shriek map of a point in DG Morse homology, from degree `-3` with coefficients in the DG
local system of the Hopf map. -/
local notation "𝔦" => ModuleCat.Hom.hom (Functor.shiftMap (HomologicalComplex.homologyFunctor _ _ 0)
  (IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀ (isMorse_sphereHeight w)
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕) (-3)
  (-3 + ((finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℤ) - finrank ℝ E)) (add_comm _ _))

namespace IsMorseSmaleMap

variable (hφs : IsMorseSmaleMap hX₀ hX₁ φ)

include hφs h₀ h₁ hf₀ hxmax hzmax in
/-- **Every nonzero class of degree `-3` lives over the fundamental class of `S²`.** Let `-f₀` have
a single critical point `x_max`, so that the Umkehr map along the Morse–Smale map `φ : M → S²` is
the shriek map `i_!` of the inclusion of a point, and let `T` represent classes `μ` of the
continuation spaces, fundamental from `x_max` to the critical point `z_max` of top index of
`-sphereHeight w` whose basin contains `φ x_max`. Then on the DG Morse homology of `S²` in degree
`-3`, with coefficients in the DG local system `C_*(F')` of the Hopf fibration, the shriek map
`i_!` kills exactly the zero class. The homology in this degree is free of rank one on a
generator playing the part of `[S³]`, so this generator, the DG Morse form of `[S³]`, lives over the
fundamental class of `S²`. -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_hopfSphere2
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints (𝓡 2) (sphereHeight w)) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) (α : (𝔇).homology (-3)) :
    𝔦 α = 0 ↔ α = 0 := by
  rw [hφs.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ (isMorse_sphereHeight w) hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hall hT hμ hφ α]
  exact (bijective_dgMorseMaxComponent_hopfSphere2_of_eq hzmax
    (sphereHeight_neg w).symm).1.eq_iff' (map_zero _)

include hφs h₀ h₁ hf₀ hxmax hzmax in
/-- **The DG Morse form of `[S³]` lives over the fundamental class of `S²`.** Under the
hypotheses of `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_hopfSphere2`, over a nontrivial ring,
let `e₀` be a point of the fibre `F'` and `x` the attaching cycle of the top cell of `S²`, so that
`e₀ · x` is a cycle of the circle fibre whose class `[S¹]` generates `H₁(F')`. Then the DG Morse
homology of `S²` with coefficients in the DG local system of the Hopf fibration has a class of
degree `-3` whose component at the maximum `z_max` is `[S¹]`, a generator playing the part of
`[S³]`, and the shriek map `i_!` of the inclusion of a point does not kill it. -/
theorem exists_coe_dgMorseMaxComponent_eq_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero_hopfSphere2
    [Nontrivial k] (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints (𝓡 2) (sphereHeight w)) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ (isMorse_sphereHeight w) c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax)
    (e₀ : MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)) :
    ∃ α : (𝔇).homology (-3),
      ((hX₁.neg (isMorse_sphereHeight w)).dgMorseMaxComponent (isMorse_sphereHeight w).neg 𝔡 𝔱
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem (isMorse_sphereHeight w) hc₁ S₁) 𝓕 hzmax (-3) α :
          (DGRightModuleCat.isDGRightModule 𝓕).Cohomology) =
        Submodule.Quotient.mk ⟨op (sphereAttachingChain h k) •
            cubicalChainModuleLof (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))
              (MooreLoopSpace Sphere2 (spherePolePoint h)) k 0
              (NormalizedCubicalChain.ofCube _ k (SingularCube.point e₀)),
          (DGRightModuleCat.isDGRightModule 𝓕).mem_cycles.2
            ((DGRightModuleCat.isDGRightModule 𝓕).map_op_smul_eq_zero_of_map_eq_zero
              (cubicalChainDifferential_sphereAttachingChain h k)
              (cubicalChainModuleDifferential_lof_zero _))⟩ ∧
      𝔦 α ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_coe_dgMorseMaxComponent_eq_hopfSphere2_of_eq
    (hX := hX₁.neg (isMorse_sphereHeight w)) (hg := (isMorse_sphereHeight w).neg) (hdense := 𝔡)
    (hθ := 𝔱) (hc := neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (S := hX₁.negMorseTwistingChainSystem (isMorse_sphereHeight w) hc₁ S₁) (k := k) hzmax
    (sphereHeight_neg w).symm e₀
  refine ⟨α, hα, fun h0 ↦ ?_⟩
  rw [hφs.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_hopfSphere2 h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax hall hT hμ hφ α] at h0
  -- The class of `e₀ · x` is not zero: `1 • (e₀ · x)` is not a boundary.
  rw [h0, map_zero, ZeroMemClass.coe_zero, eq_comm,
    (DGRightModuleCat.isDGRightModule 𝓕).quotientMk_eq_zero_iff,
    (DGRightModuleCat.isDGRightModule 𝓕).mem_boundaries] at hα
  obtain ⟨β, hβ⟩ := hα
  exact one_ne_zero (eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2 k e₀
    (r := 1) ⟨β, by rw [one_smul]; exact hβ⟩)

end IsMorseSmaleMap

end Shriek

end IsAdaptedPseudoGradient

end TauCeti
