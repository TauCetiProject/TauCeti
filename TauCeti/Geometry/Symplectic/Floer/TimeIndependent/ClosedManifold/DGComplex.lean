/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.BarraudCornea
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.DGComplex
import TauCeti.Algebra.Homology.DG.Twisted.Reindex
import TauCeti.Geometry.Manifold.Morse.DG.Pullback

/-!
# The DG Floer complex of a small autonomous Hamiltonian is the DG Morse complex

Let `(M, ω)` be a closed weakly exact symplectic manifold of dimension `2n`, `J₀` a smooth almost
complex structure tamed by `ω`, and `H : M → ℝ` a smooth function whose contractible one-periodic
orbits are nondegenerate, such that all Floer trajectories of the autonomous Hamiltonian `H` for
`J₀` are time-independent, as for a small multiple of a fixed function. Let `X` be a pseudo-gradient
adapted to the Morse function `-H` with `J₀ X_H = ε X`, `ε > 0`. The contractible orbits of `H` are
then the critical points of `-H`, the compactified Floer moduli spaces are the spaces of broken
trajectories of `X`, and the Barraud–Cornea cocycle of Floer theory is the image of that of Morse
theory under the constant loops
(`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.BarraudCornea`). This file draws
the conclusion for the complexes: for every DG local system `𝓕`, the DG Floer complex is the DG
Morse complex of `-H` with coefficients in the restriction of `𝓕` to the constant loops, shifted,

`FC(H; 𝓕) ≅ CM(-H; i^* 𝓕)[d]`,

naturally in `𝓕` (`dgFloerComplexFunctorOfMorseIso`). Here the orbits are graded by the Morse index
plus a constant `d`. For `d = -n` this is the grading of Floer theory, by the Conley–Zehnder index,
and since `C^k = C_{-k}` in the cohomological grading of Tau Ceti, the isomorphism is
`FC_k(H; 𝓕) ≅ CM_{k + n}(-H; i^* 𝓕)` in homological grading. This is the isomorphism
`FH_*(M; 𝓕) ≅ H_{* + n}(M; i^* 𝓕)` of Barraud, Damian, Humilière and Oancea (their Theorem 3.37)
for these Hamiltonians, on the level of complexes. The trajectories are parametrized through
levels `c`, which are assumed to avoid the critical values of `-H` and to be dense between them.

## The constant loops

The coefficients enter through collapse maps. A DG local system lives on a pointed space `(Y, y₀)`,
and a map `θ : 𝓛M → Y` sending the loops of the orbits to `y₀` evaluates Floer trajectories into the
loops of `Y`. In Morse theory the same role is played by a map `θ₀ : M → Z` sending the critical
points to `z₀`. The comparison is made for a map `ψ : Z → Y` of pointed spaces with
`θ ∘ const = ψ ∘ θ₀`, and the coefficients on the Morse side are `ψ^* 𝓕`. The basic example is
`Z = M`, `Y = 𝓛M`, `ψ` the inclusion `i` of the constant loops, `θ₀` a map homotopic to the identity
which collapses the critical points to a point `m₀`, and `θ` the composition of loops with `θ₀`;
then `ψ^* 𝓕 = i^* 𝓕`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`:

* `dgFloerComplexFunctorOfMorse`: the DG Floer complex of `H` for the image of a Morse chain system,
  as a functor of the coefficients.
* `dgFloerComplexFunctorOfMorseIso`: its identification with the shifted DG Morse complex.
* `dgFloerHomologyOfMorseIso`: the isomorphism of homology.

## Main results

* `twistedCochainComplexXEquiv_dgFloerComplexFunctorOfMorseIso_hom_app_f`: in degree `k` the
  isomorphism moves the coefficient of an orbit to its critical point, with the sign `(-1)^(d k)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.12 and Theorem 3.37.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories

universe uM

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y} {θ₀ : C(M, Z)} {z₀ : Z} {ψ : C(Z, Y)}

variable [CompactSpace M] {ι : Type*} {c : ι → ℝ}
  (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hX : IsAdaptedPseudoGradient (-H) X)
  (hf : IsMorse 𝓘(ℝ, E) (-H))
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
    IsNondegenerateFixedPt 𝓘(ℝ, E)
      (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))
  (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
  (hdense : ∀ p q : criticalPoints 𝓘(ℝ, E) (-H), Ioo ((-H) q) ((-H) p) ⊆ closure (range c))
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) (-H))]
  [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
  {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
  {d : ℤ} (hind : ∀ x, ind x = (manifoldMorseIndex 𝓘(ℝ, E) (-H) (hti.orbitEquivCriticalPoints
    hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff x) : ℤ) + d)
  (hθ₀ : ∀ p : criticalPoints 𝓘(ℝ, E) (-H), θ₀ p = z₀) (hψ : ψ z₀ = y₀)
  (hcomp : θ.comp ContinuousMap.const' = ψ.comp θ₀)
  (S : TwistingChainSystem (fun p : criticalPoints 𝓘(ℝ, E) (-H) ↦
    (manifoldMorseIndex 𝓘(ℝ, E) (-H) p : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The DG Floer complex of a small autonomous Hamiltonian**, as a functor of the coefficients:
the DG Floer complex of `H` and `J₀` for the image `floerChainSystem` of a chain system `S` on the
trajectory spaces of the pseudo-gradient `X` of `-H`. The contractible one-periodic orbits of `H`
are nondegenerate, and the levels `c` avoid the critical values of `-H` and are dense between them.
The orbits are graded by the Morse index plus a constant `d`, and the trajectories are evaluated
through a map `θ` of the free loop space which is `ψ ∘ θ₀` on the constant loops, for a map `θ₀`
collapsing the critical points. -/
abbrev dgFloerComplexFunctorOfMorse :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  hJ.autonomousDGFloerComplexFunctor hωe (isMorse_neg_iff.1 hf).contMDiff
    (hti.ne_contractibleLoopAction hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff hωe hc) hnd
    (hti.Ioo_contractibleLoopAction_subset hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff
      hωe hdense)
    (hti.apply_orbitCircleLoop_eq_of_comp_const' hJ.isNondegenerate
      (isMorse_neg_iff.1 hf).contMDiff hθ₀ hψ hcomp)
    (hti.floerChainSystem hJ hωe (isMorse_neg_iff.1 hf).contMDiff hε hXH hX hc hind S)

/-- **The DG Floer complex of a small autonomous Hamiltonian is the shifted DG Morse complex**
(Barraud–Damian–Humilière–Oancea, Theorem 3.37, for these Hamiltonians and on the level of
complexes). Let the contractible one-periodic orbits of `H` be nondegenerate, let all Floer
trajectories of `H` for `J₀` be time-independent, and let `X` be a pseudo-gradient adapted to the
Morse function `-H` with `J₀ X_H = ε X`, `ε > 0`. Let the levels `c` avoid the critical values of
`-H` and be dense between them. If the orbits are graded by the Morse index plus `d`, then
`FC(H; 𝓕) ≅ CM(-H; ψ^* 𝓕)[d]`, naturally in the DG local system `𝓕`. For `ψ` the inclusion of the
constant loops and `d = -n`, where `2n` is the dimension of `M`, this is
`FC_k(H; 𝓕) ≅ CM_{k + n}(-H; i^* 𝓕)` in homological grading. -/
def dgFloerComplexFunctorOfMorseIso :
    hti.dgFloerComplexFunctorOfMorse.{uM} hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S ≅
      DGLocalSystem.pullback R ψ hψ ⋙ hX.dgMorseComplexFunctor hf hdense hθ₀ hc S ⋙
        shiftFunctor _ d :=
  TwistingCocycle.twistedCochainComplexFunctorReindexIso
      (hti.orbitEquivCriticalPoints hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff) d hind
      (mQ := hX.barraudCorneaCocycle hf hdense (θ := ψ.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ ψ hψ) hc S) (fun x y ↦ by
        rw [← hX.map_loopChainMap_barraudCorneaCocycle hf hdense hθ₀ ψ hψ hc, TwistingCocycle.map_m]
        exact (hti.autonomousBarraudCorneaCocycle_floerChainSystem_m_eq_loopChainMap hJ hωe hε hXH
          hX hf hnd hc hdense hθ₀ hψ hcomp hind S x y).symm) ≪≫
    Functor.isoWhiskerRight
      (hX.dgMorseComplexFunctorPullbackIso hf hdense hθ₀ ψ hψ hc S).symm (shiftFunctor _ d)

/-- **The comparison of the complexes on elements.** In degree `k`, the isomorphism of the DG Floer
complex with the shifted DG Morse complex sends a family `a` of coefficients indexed by the orbits
to the family of the coefficients `(-1)^(d k) a (x_p)` at the critical points `p`, where `x_p` is
the constant loop at `p`. -/
theorem twistedCochainComplexXEquiv_dgFloerComplexFunctorOfMorseIso_hom_app_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ)
    (a : ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp
      S).obj 𝓕).X k) (p : criticalPoints 𝓘(ℝ, E) (-H)) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R ψ hψ) 𝓕
        ((twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ₀ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ₀ hc S).twisting
          ((DGLocalSystem.pullback R ψ hψ).obj 𝓕).isDGRightModule (k + d)
          ((((hti.dgFloerComplexFunctorOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ
            hcomp S).hom.app 𝓕).f k).hom a)).val p) =
      (d * k).negOnePow • (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a).val
        ((hti.orbitEquivCriticalPoints hJ.isNondegenerate
          (isMorse_neg_iff.1 hf).contMDiff).symm p) := by
  -- The comparison is the reindexing isomorphism followed by the shifted inverse of the
  -- identification of the pulled-back DG Morse complex. The component is computed as a term: the
  -- isomorphism is stated between the functors `dgFloerComplexFunctorOfMorse` and
  -- `hX.dgMorseComplexFunctor`, its factors between their objects, the twisted cochain complexes,
  -- and these agree only by definition, so `Iso.trans_hom` and `Functor.whiskerRight_app` do not
  -- rewrite it.
  have h : (hti.dgFloerComplexFunctorOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp
      S).hom.app 𝓕 = (TwistingCocycle.twistedCochainComplexReindexIso _ d hind _ 𝓕).hom ≫
        (hX.dgMorseComplexPullbackIso hf hdense hθ₀ ψ hψ hc S 𝓕).inv⟦d⟧' :=
    (eq_whisker (congrArg Iso.hom
      (TwistingCocycle.twistedCochainComplexFunctorReindexIso_app _ d hind _ 𝓕)) _).trans
      (whisker_eq _ (congrArg (shiftFunctor (CochainComplex (ModuleCat R) ℤ) d).map
        (congrArg Iso.inv (hX.dgMorseComplexFunctorPullbackIso_app hf hdense hθ₀ ψ hψ hc S 𝓕))))
  rw [h, HomologicalComplex.comp_f]
  -- The composite in degree `k` passes through `(CM⟦d⟧)^k`, which is `CM^(k + d)` only by
  -- definition, so `ModuleCat.hom_comp` and `CochainComplex.shiftFunctor_map_f'` do not rewrite
  -- it either: the two element formulas are chained as terms, applying the second map to the
  -- value of the first.
  refine (congrArg (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R ψ hψ) 𝓕) (congrFun
    (hX.twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_inv_f hf hdense hθ₀ ψ hψ hc S 𝓕
      (k + d) _) p)).trans ((LinearEquiv.apply_symm_apply _ _).trans ?_)
  exact congrFun
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply
      _ d hind _ 𝓕 k a) p

/-- **The DG Floer homology of a small autonomous Hamiltonian is DG Morse homology**, with the
degree moved by the constant `d` between the gradings, under the hypotheses of
`dgFloerComplexFunctorOfMorseIso`. For `d = -n` and `ψ` the inclusion of the constant loops this is
`FH_j(H; 𝓕) ≅ H_{j + n}(M; i^* 𝓕)`, for `k = -j` and `k' = -(j + n)`. -/
def dgFloerHomologyOfMorseIso (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k k' : ℤ) (hk : d + k = k') :
    ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S).obj
      𝓕).homology k ≅
      (hX.dgMorseComplex hf hdense hθ₀ hc S ((DGLocalSystem.pullback R ψ hψ).obj 𝓕)).homology k' :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso ((hti.dgFloerComplexFunctorOfMorseIso hJ hωe hε
      hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S).app 𝓕) ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ d k k' hk).app _

/-- The isomorphism of DG Floer homology with DG Morse homology is induced by that of the
complexes. -/
theorem dgFloerHomologyOfMorseIso_hom (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k k' : ℤ)
    (hk : d + k = k') :
    (hti.dgFloerHomologyOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S 𝓕 k k'
        hk).hom =
      HomologicalComplex.homologyMap ((hti.dgFloerComplexFunctorOfMorseIso hJ hωe hε hXH hX hf hnd
          hc hdense hind hθ₀ hψ hcomp S).hom.app 𝓕) k ≫
        (CochainComplex.ShiftSequence.shiftIso _ d k k' hk).hom.app _ :=
  (rfl)

/-- **The isomorphism of DG Floer homology with DG Morse homology is natural in the
coefficients.** -/
@[reassoc]
theorem dgFloerHomologyOfMorseIso_hom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (φ : 𝓕 ⟶ 𝓖)
    (k k' : ℤ) (hk : d + k = k') :
    HomologicalComplex.homologyMap ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc
          hdense hind hθ₀ hψ hcomp S).map φ) k ≫
        (hti.dgFloerHomologyOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S 𝓖 k k'
          hk).hom =
      (hti.dgFloerHomologyOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S 𝓕 k k'
          hk).hom ≫
        HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
          ((DGLocalSystem.pullback R ψ hψ).map φ)) k' := by
  -- The squares are pasted as terms: `(homologyFunctor _ _ _).map` is `homologyMap`, and the
  -- objects of `dgMorseComplexFunctor` are the DG Morse complexes, only up to unfolding.
  have h₁ := (CommSq.mk ((hti.dgFloerComplexFunctorOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind
    hθ₀ hψ hcomp S).hom.naturality φ)).map (HomologicalComplex.homologyFunctor (ModuleCat R) _ k)
  have h₂ := CommSq.mk
    ((CochainComplex.ShiftSequence.shiftIso (ModuleCat R) d k k' hk).hom.naturality
    ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map ((DGLocalSystem.pullback R ψ hψ).map φ)))
  exact (h₁.vert_comp h₂).w

end TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories
