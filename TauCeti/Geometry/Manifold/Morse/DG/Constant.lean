/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Classical

/-!
# DG Morse homology with trivial coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system on
the spaces of broken trajectories, graded by the Morse index, that gives each trajectory between
critical points of consecutive index its sign for orientations `𝔬` of the unstable manifolds. Its
Barraud–Cornea cocycle evaluates the chains of `S` into the Moore loops of a space `Y` at `y₀`,
through a map `θ : M → Y` sending every critical point to `y₀`.

The trivial DG local system `R` on `(Y, y₀)` is the classical local system with constant fibre
`R`, read as a DG local system concentrated in degree zero. With these coefficients the DG Morse
complex is the integral Morse complex of `(f, X)` with coefficients in `R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseComplex`), extended along `n ↦ -n`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso`): the DG Morse complex
with coefficients in a classical local system `L` is the Morse complex with coefficients in `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`), the pullback of a
constant system is constant, and the Morse complex with constant coefficients is the extended
integral Morse complex
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexConstantIso`).

So DG Morse homology with trivial coefficients `R` is integral Morse homology with coefficients in
`R`, through the grading `C^{-n} = C_n`: in degree `-n` it is the integral Morse homology of
degree `n` (`IsMorseSmale.dgMorseComplexConstantHomologyIso`). The integral Morse boundary squares
to zero as soon as such a chain system exists
(`IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem`), so
the integral Morse complex is defined.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `dgMorseComplexConstantIso`: the DG Morse complex with trivial coefficients `R` is the integral
  Morse complex extended along `n ↦ -n`, with components described by
  `dgMorseComplexConstantIso_hom_f` and
  `twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f`.
* `dgMorseComplexConstantHomologyIso`: its homology.
* `signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem`: a signed twisting
  chain system makes the integral Morse boundary square to zero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f)
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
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

include hS in
/-- **`∂² = 0` for the integral Morse boundary from a signed twisting chain system.** Under the
Morse–Smale condition, if a twisting chain system `S` with coefficients in `R`, graded by the Morse
index, gives each trajectory between critical points of consecutive index its sign for the
orientations `𝔬`, then the integral Morse boundary with coefficients in `R` squares to zero. -/
theorem signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ ?_
  have hcomp : ∀ c : criticalPoints 𝓘(ℝ, E) f →₀ R,
      (fun q ↦ hX.signedMorseBoundary 𝔬 hf R c q) =
        hX.twistedMorseBoundary 𝔬
          ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
          (fun p ↦ c p) :=
    fun c ↦ funext fun q ↦ (h.twistedMorseBoundary_constant_eq_signedMorseBoundary hf c q).symm
  -- The integral Morse boundary is the Morse boundary with constant coefficients, which is the one
  -- with coefficients in the pullback of the constant system along the map to a point: the twisted
  -- differential of the Barraud–Cornea cocycle of `S` evaluated into a point, which squares to zero
  -- by the twisting equation.
  have h0 : hX.twistedMorseBoundary 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
      (hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (fun p ↦ c p)) = 0 :=
    LinearMap.congr_fun
      (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense
        (Y := TopCat.of PUnit.{u + 1}) (θ := ContinuousMap.const M PUnit.unit)
        (y₀ := PUnit.unit) (fun _ ↦ rfl) hc S 𝔬 hS
        ((LocalCoefficientSystem.constantFunctor _).obj (ModuleCat.of R R))) (fun p ↦ c p)
  rw [← hcomp, ← hcomp] at h0
  exact congrFun h0 q

/-- **The DG Morse complex with trivial coefficients is the integral Morse complex.** Under the
Morse–Smale condition, let `S` be a twisting chain system graded by the Morse index that gives each
trajectory between critical points of consecutive index its sign for the orientations `𝔬`. With
coefficients in the trivial DG local system `R` on `(Y, y₀)`, the classical local system with
constant fibre `R`, the DG Morse complex of `S` is isomorphic to the integral Morse complex of
`(f, X)` with coefficients in `R`, extended along `n ↦ -n`. -/
noncomputable def dgMorseComplexConstantIso :
    hX.dgMorseComplex hf hdense hθ hc S
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
          (ModuleCat.of R R))) ≅
      (hX.signedMorseComplex 𝔬 hf R
        (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf hdense
          hc S 𝔬 hS)).extend ComplexShape.embeddingDownNat :=
  -- The pullback along `θ` of the constant system is the constant system on `M`
  -- (`TauCeti.LocalCoefficientSystem.pullbackConstantIso` is the identity).
  h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS _ ≪≫ h.twistedMorseComplexConstantIso _

/-- In degree `-n`, the inverse of `dgMorseComplexConstantIso` sends a function on the critical
points of index `n`, in the term of degree `-n` of the extended integral Morse complex, to the chain
of the DG Morse complex given by its values, extended by zero to the other critical points. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber _) (-(n : ℤ))
        (((h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS).inv.f (-(n : ℤ))).hom
          ((((hX.signedMorseComplex 𝔬 hf R
            (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf
              hdense hc S 𝔬 hS)).extendXIso ComplexShape.embeddingDownNat (i := n) rfl).inv).hom
            g)) :
        criticalPoints 𝓘(ℝ, E) f →
          ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk y₀)) =
      fun p ↦ g.mapDomain Subtype.val p := by
  have key := h.twistedCochainComplexXEquiv_dgMorseComplexClassicalIso_inv_f hf hdense hθ hc S 𝔬
    hS ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)) (-(n : ℤ))
    (h.twistedMorseComplexConstantXEquiv
      (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf hdense hc S
        𝔬 hS) n g)
  rw [← twistedMorseComplexConstantIso_inv_f] at key
  refine key.trans (funext fun p ↦ ?_)
  rw [criticalPointsFiberTransportEquiv_symm_apply, twistedMorseComplexConstantIso_inv_f]
  simp only [LocalCoefficientSystem.transport_constantFunctor]
  -- The inverse of the transport `LinearEquiv.refl` in the constant system is the identity, and
  -- the pullback along `θ` of the constant system is the constant system on `M`, both by
  -- definition (`TauCeti.LocalCoefficientSystem.pullbackConstantIso` is the identity); the fibres
  -- are `R` only up to unfolding `constantFunctor`, so this is applied in term mode.
  exact (congrFun (twistedMorseComplexToChains_apply (-(n : ℤ)) _).symm p).trans
    (congrFun (twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv h _ n g) p)

/-- In degree `-n`, the isomorphism `dgMorseComplexConstantIso` sends a chain of the DG Morse
complex with trivial coefficients `R` whose family of values (`twistedCochainComplexXEquiv`) is a
function `g` on the critical points of index `n`, extended by zero to the other critical points, to
`g`, in the term of degree `-n` of the extended integral Morse complex. -/
theorem dgMorseComplexConstantIso_hom_f (n : ℕ)
    (x : (hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of R R)))).X (-(n : ℤ)))
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R)
    (hx : (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber _) (-(n : ℤ))
        x :
        criticalPoints 𝓘(ℝ, E) f →
          ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk y₀)) =
      fun p ↦ g.mapDomain Subtype.val p) :
    ((h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS).hom.f (-(n : ℤ))).hom x =
      (((hX.signedMorseComplex 𝔬 hf R
        (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf hdense
          hc S 𝔬 hS)).extendXIso ComplexShape.embeddingDownNat (i := n) rfl).inv).hom g := by
  -- The chain `x` is the image of `g` under the inverse isomorphism.
  obtain rfl := (twistedCochainComplexXEquiv _ _ _ _).injective (Subtype.ext (hx.trans
    (h.twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f hf hdense hθ hc S 𝔬 hS n
      g).symm))
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]

/-- **DG Morse homology with trivial coefficients is integral Morse homology.** Under the
hypotheses of `dgMorseComplexConstantIso`, the DG Morse homology of degree `-n` with coefficients
in the trivial DG local system `R` is the integral Morse homology of degree `n` with coefficients
in `R`. -/
noncomputable def dgMorseComplexConstantHomologyIso (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
          (ModuleCat.of R R)))).homology (-(n : ℤ)) ≅
      (hX.signedMorseComplex 𝔬 hf R
        (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf hdense
          hc S 𝔬 hS)).homology n :=
  HomologicalComplex.homologyMapIso (h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS)
      (-(n : ℤ)) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
