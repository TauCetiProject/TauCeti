/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Complex
public import TauCeti.Geometry.Manifold.Morse.DG.Classical

/-!
# DG Morse homology with coefficients in a local system on the manifold

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system on
the spaces of broken trajectories, graded by the Morse index, that gives each trajectory between
critical points of consecutive index its sign. Barraud, Damian, Humilière and Oancea evaluate the
chains of `S` into the Moore loops of `M` itself, through a map `θ : M → M` that sends every
critical point to one base point `y₀`: the collapse of an embedded tree through the critical points,
followed by a homotopy inverse of that collapse. So `θ` is homotopic to the identity, though it does
not fix the critical points.

For a map `θ : M → Y` sending every critical point to `y₀` and a local system `L` on `Y`, the DG
Morse complex with coefficients in `L`, read at `y₀` as a DG local system concentrated in degree
zero, is isomorphic to the Morse complex with coefficients in the pullback `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`).
This file removes the pullback when `Y = M` and `θ` is homotopic to the identity. Transport along
the paths `t ↦ H(t, x)` traced by a homotopy `H` from `θ` to the identity identifies `θ^* L` with
`L` (`TauCeti.LocalCoefficientSystem.pullbackHomotopyIso`,
`TauCeti.LocalCoefficientSystem.pullbackIdIso`), and isomorphic local systems give isomorphic Morse
complexes (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexIso`). The Morse
complex with coefficients in `L` is built from the unconditional `∂² = 0` with local coefficients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`).
Hence:

* **Classical recovery.** The DG Morse complex with coefficients in `L`, concentrated in degree
  zero, is isomorphic to the Morse complex with coefficients in `L`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalHomotopyIso`). On the
  chains it transports the value at each critical point `x` from `L(y₀)` to `L(θ x)` along
  `θ x = y₀`, and then to `L(x)` along the track of the homotopy
  (`IsMorseSmale.twistedMorseComplexXEquiv_dgMorseComplexClassicalHomotopyIso_hom_f`, with
  `IsMorseSmale.twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f` for the first step).

So, for a DG local system concentrated in degree zero, DG Morse homology is Morse homology with
classical local coefficients, with no pullback along the evaluation map left over.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `dgMorseComplexClassicalHomotopyIso`: the DG Morse complex with coefficients in a classical local
  system `L` on `M` is isomorphic to the Morse complex with coefficients in `L`.
* `twistedMorseComplexXEquiv_dgMorseComplexClassicalHomotopyIso_hom_f`: its value on chains.
* `transport_classicalAction_barraudCorneaCocycle_m`: the entries of the Barraud–Cornea cocycle act
  on the fibre of `L` at `y₀` as the components of the Morse boundary with coefficients in `L`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 5.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u w

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (H : θ.Homotopy (ContinuousMap.id M)) (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of M))

include hθ hS H

/-- **The DG Morse complex with coefficients in a classical local system on `M` is the Morse complex
with local coefficients.** Under the Morse–Smale condition, let `S` be a twisting chain system
graded by the Morse index that gives each trajectory between critical points of consecutive index
its sign, with its Barraud–Cornea cocycle evaluated through a map `θ : M → M` homotopic to the
identity, as the collapse of a tree through the critical points followed by a homotopy inverse is.
For a local system `L` on `M`, the DG Morse complex of `S` with coefficients in `L`, read at `y₀` as
a DG local system concentrated in degree zero (`TauCeti.classicalDGLocalSystem`), is isomorphic to
the Morse complex of `f` with coefficients in `L` itself
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex`). So DG Morse homology with
coefficients concentrated in degree zero is Morse homology with local coefficients. -/
noncomputable def dgMorseComplexClassicalHomotopyIso :
    hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L) ≅
      h.twistedMorseComplex hf 𝔬 L :=
  h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L ≪≫
    h.twistedMorseComplexIso hf 𝔬
      ((LocalCoefficientSystem.pullbackHomotopyIso H).app L ≪≫
        (LocalCoefficientSystem.pullbackIdIso _).app L)

/-- On the chains of degree `n`, the isomorphism of the DG Morse complex with coefficients in a
classical local system `L` on `M` with the Morse complex with coefficients in `L` is the
isomorphism with the Morse complex with coefficients in `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`), which transports the
value at each critical point `x` from `L(y₀)` to `L(θ x)`, followed at each `x` by the transport
from `L(θ x)` to `L(x)` along the path `t ↦ H(t, x)` traced by the homotopy. -/
theorem twistedMorseComplexXEquiv_dgMorseComplexClassicalHomotopyIso_hom_f (n : ℤ)
    (g : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf 𝔬 _ n
        (((h.dgMorseComplexClassicalHomotopyIso hf hdense hθ hc S 𝔬 hS H L).hom.f n).hom g) :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) x =
      L.map ⟦H.evalAt x⟧
        ((h.twistedMorseComplexXEquiv hf 𝔬 _ n
          (((h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L).hom.f n).hom g) :
            (p : criticalPoints 𝓘(ℝ, E) f) →
              ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
                (FundamentalGroupoid.mk (p : M))) x) := by
  simp only [dgMorseComplexClassicalHomotopyIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, twistedMorseComplexIso_hom,
    twistedMorseComplexXEquiv_twistedMorseComplexMap_f, NatTrans.comp_app, Iso.app_hom,
    LocalCoefficientSystem.pullbackHomotopyIso_hom_app_app,
    LocalCoefficientSystem.pullbackIdIso_hom_app_app]
  -- The identity component is on a fibre of `id^* L`, which is that of `L` only up to unfolding
  -- the pullback, so it is removed definitionally.
  rfl

/-- **Classical recovery on `M`, entry by entry.** For a local system `L` on `M`, the entry at
`(x, y)` of the Barraud–Cornea cocycle acts on `L(y₀)` as the component from `x` to `y` of the Morse
boundary of `f` with coefficients in `L`, when `L(y₀)` is identified with the fibre of `L` at each
critical point `x` by the transport along the path from `y₀ = θ x` to `x` traced by the homotopy
`H`. -/
theorem transport_classicalAction_barraudCorneaCocycle_m (x y : criticalPoints 𝓘(ℝ, E) f)
    (a : L.obj (FundamentalGroupoid.mk y₀)) :
    LocalCoefficientSystem.transport L
        ((Path.Homotopic.Quotient.mk (H.evalAt (y : M))).cast (hθ y).symm rfl :
          Path.Homotopic.Quotient y₀ (y : M))
        (classicalAction L (MulOpposite.op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) a) =
      hX.twistedMorseBoundaryMap 𝔬 L x y (LocalCoefficientSystem.transport L
        ((Path.Homotopic.Quotient.mk (H.evalAt (x : M))).cast (hθ x).symm rfl :
          Path.Homotopic.Quotient y₀ (x : M)) a) := by
  -- The transport from `L(y₀)` to `L(z)` is the one to `L(θ z)` along `θ z = y₀`, followed by the
  -- isomorphism `θ^* L ≅ L` of the homotopy.
  let η : (LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L ⟶ L :=
    (LocalCoefficientSystem.pullbackHomotopyIso H).hom.app L ≫
      (LocalCoefficientSystem.pullbackIdIso _).hom.app L
  have hη (z : criticalPoints 𝓘(ℝ, E) f) (b : L.obj (FundamentalGroupoid.mk y₀)) :
      LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.mk (H.evalAt (z : M))).cast (hθ z).symm rfl :
            Path.Homotopic.Quotient y₀ (z : M)) b =
        η.app (FundamentalGroupoid.mk (z : M)) (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ z)) b) := by
    have hcast {x' : TopCat.of M} (p : Path.Homotopic.Quotient x' (z : TopCat.of M))
        (hx' : x' = y₀) :
        LocalCoefficientSystem.transport L (p.cast hx'.symm rfl) b =
          LocalCoefficientSystem.transport L p (LocalCoefficientSystem.transport L
            ((Path.Homotopic.Quotient.refl y₀).cast rfl hx') b) := by
      subst hx'
      rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
      exact congrArg (LocalCoefficientSystem.transport L p)
        (LinearEquiv.congr_fun (LocalCoefficientSystem.transport_refl L _) b).symm
    refine (hcast _ (hθ z)).trans ?_
    simp only [η, NatTrans.comp_app, LocalCoefficientSystem.pullbackHomotopyIso_hom_app_app,
      LocalCoefficientSystem.pullbackIdIso_hom_app_app]
    -- The identity component is on a fibre of `id^* L`, which is that of `L` only up to unfolding
    -- the pullback, so it is removed definitionally.
    exact LocalCoefficientSystem.transport_apply L _ _
  rw [h.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap hf hdense hθ hc
    (fun _ ↦ rfl) S 𝔬 hS L x y, hη, hη]
  -- The fibres of `θ^* L` are those of `L` only up to unfolding the pullback, so naturality is
  -- applied as a term.
  exact (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans
    (twistedMorseBoundaryMap_naturality η x y _)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
